"""Numerical search for the certificate in Angular regularity and the filling area of the circle.
Use one BLAS thread. Only check_profile.py determines proof validity.
The default mode converts the supplied grid solution to an integer witness.
--search repeats the barrier search starting from the radial solution.
--restart also recomputes that radial solution. Numerical choices may differ.
"""

import argparse
import gzip
import json
import time
from math import pi
import numpy as np
import scipy.fft as ft
from scipy.interpolate import CubicSpline
from audit_profile import fastpoly as poly

B = 1 << 50


def knots(n, power):
    return 1 - (1 - np.arange(n + 1) / n) ** power


def bandwidth(N):
    x = np.full(N, 0.45)
    ts = [0, 0.49, 0.43, 0.466, 0.44, 0.453, 0.448, 0.451, 0.449]
    x[: min(N, len(ts))] = ts[:N]
    return x


class Radial:
    """Maximize the action on an angular grid by a log determinant barrier.
    The free variables are the knot values of h, the one-sided values of f,
    and one positive multiplier per angular node and radial endpoint.
    Eliminate the local multiplier and f steps, then solve the block
    tridiagonal Newton system for the h steps by forward elimination.
    """

    def __init__(self, n, L, m, power=1.45, tt=None, bend=0.0):
        self.n = n
        self.L = L
        self.m = m
        t = 0.5 * pi * (np.arange(m) + 0.5) / m
        self.wt = wt = (1 - bend * np.cos(2 * t)) / m
        t = t - bend * 0.5 * np.sin(2 * t)
        j = np.arange(1, 2 * L, 2)
        self.j = j
        self.c = C = np.sqrt(2 * wt[:, None]) * np.cos(t[:, None] * j)
        self.s = S = np.sqrt(2 * wt[:, None]) * np.sin(t[:, None] * j)
        ts = bandwidth(L) if tt is None else tt
        self.ts = ts
        self.kernel = (C * ts) @ S.T
        self.ext = (ts / (2 * j**3)).sum()
        self.fixed = int(isinstance(power, np.ndarray))
        self.r = r = power if self.fixed else knots(n, power)
        dr = np.diff(r)
        self.w = np.column_stack(
            [dr * (2 * r[:-1] + r[1:]) / 6, dr * (r[:-1] + 2 * r[1:]) / 6]
        ).ravel()
        self.wb = ((np.mean(self.w) if self.fixed else 0.5 / (2 * n)) + self.w) * 0.5
        self.diff = np.empty((2 * n, 2))
        self.diff[::2, 0] = 1 - r[:-1] / dr
        self.diff[::2, 1] = r[:-1] / dr
        self.diff[1::2, 0] = -r[1:] / dr
        self.diff[1::2, 1] = 1 + r[1:] / dr
        self.var = np.zeros((2 * n, 1 + 2 * (L - 1), 2 * (L - 1)))
        for a in range(2):
            id = np.arange(L - 1)
            self.var[:, id + 1, a * (L - 1) + id] = self.diff[:, a, None]
            self.var[a::2, id + L, a * (L - 1) + id] = j[1:]
        self.basis = np.zeros((2 * m, 2 * L))
        self.basis[:m, :L] = C
        self.basis[m:, L:] = S
        self.A = np.r_[np.zeros(L, int), np.full(L - 1, L, int)]
        self.B = np.r_[L + np.arange(L), np.arange(1, L)]
        self.f = np.zeros(2 * n)
        self.h = np.zeros((n + 1, L - 1))
        self.mats = np.ones((2 * n, m))
        self.now = time.time()

    def objective(self, f, h):
        return float(f @ self.w + h[-1] @ (1 / self.j[1:]) + self.ext)

    def state(self, f, h, mt):
        m = self.m
        L = self.L
        U = self.diff[:, 0, None] * np.repeat(h[:-1], 2, axis=0) + self.diff[
            :, 1, None
        ] * np.repeat(h[1:], 2, axis=0)
        V = np.stack((h[:-1], h[1:]), axis=1).reshape(-1, L - 1) * self.j[1:]
        B = (
            (f[:, None] * self.c[:, 0] + V @ self.c[:, 1:].T)[:, :, None]
            * self.s[:, 0][None, None, :]
            + self.c[:, 0][None, :, None] * (U @ self.s[:, 1:].T)[:, None, :]
            + self.kernel[None, :, :]
        )
        X = np.zeros((2 * self.n, 2 * m, 2 * m))
        X[:, :m, m:] = -B
        X[:, m:, :m] = -B.transpose(0, 2, 1)
        i = np.arange(m)
        X[:, i, i] = mt
        X[:, m + i, m + i] = mt
        return X

    def derivatives(self, X, mu):
        m = self.m
        L = self.L
        n = self.n
        Z = np.linalg.inv(X)
        Z = (Z + Z.transpose(0, 2, 1)) * 0.5
        M = (
            Z[:, :m, :m] ** 2
            + Z[:, m:, m:] ** 2
            + Z[:, :m, m:] ** 2
            + Z[:, m:, :m] ** 2
        )
        gm = -(
            np.diagonal(Z[:, :m, :m], axis1=1, axis2=2)
            + np.diagonal(Z[:, m:, m:], axis1=1, axis2=2)
        )
        Y = Z @ self.basis
        R = self.basis.T @ Y
        A = self.A
        B = self.B
        F = -2 * (Y[:, :m, A] * Y[:, :m, B] + Y[:, m:, A] * Y[:, m:, B])
        H = 2 * (
            R[:, A[:, None], A] * R[:, B[:, None], B]
            + R[:, A[:, None], B] * R[:, B[:, None], A]
        )
        g = 2 * R[:, A, B]
        g[:, 0] -= self.w / self.wb / mu
        W = np.linalg.inv(M)
        W = (W + W.transpose(0, 2, 1)) * 0.5
        u = W @ self.wt
        W -= u[:, :, None] * u[:, None, :] / (u @ self.wt)[:, None, None]
        WF = W @ F
        Wg = (W @ gm[:, :, None])[:, :, 0]
        H -= F.transpose(0, 2, 1) @ WF
        H = (H + H.transpose(0, 2, 1)) * 0.5
        g -= (F.transpose(0, 2, 1) @ Wg[:, :, None])[:, :, 0]
        vv = self.var[:, 1:, :]
        a = H[:, 0, 0].copy()
        A = H[:, 0, 1:].copy()
        Hv = H[:, 1:, 1:] - A[:, :, None] * A[:, None, :] / a[:, None, None]
        gv = g[:, 1:] - g[:, 0, None] * A / a[:, None]
        HH = (vv.transpose(0, 2, 1) @ Hv @ vv) * self.wb[:, None, None]
        gg = (vv.transpose(0, 2, 1) @ gv[:, :, None])[:, :, 0] * self.wb[:, None]
        HH = HH[::2] + HH[1::2]
        gg = gg[::2] + gg[1::2]
        l = L - 1
        D = np.zeros((n + 1, l, l))
        D[:-1] = HH[:, :l, :l]
        D[1:] += HH[:, l:, l:]
        E = HH[:, :l, l:]
        w = np.zeros_like(self.h)
        w[:-1] = -gg[:, :l]
        w[1:] -= gg[:, l:]
        w[-1] += 1 / self.j[1:] / mu
        # h(0) free. B=r*h is Lipschitz at origin
        dh = np.zeros_like(w)
        for i in range(self.fixed, n):
            D[i] = (D[i] + D[i].T) * 0.5
            M = np.linalg.solve(D[i], np.column_stack([E[i], w[i]]))
            E0 = E[i].T
            D[i + 1] -= E0 @ M[:, :l]
            w[i + 1] -= E0 @ M[:, l]
            dh[i] = M[:, l]
            E[i] = M[:, :l]
        dh[n] = np.linalg.solve(D[n], w[n])
        for i in range(n - 1, self.fixed - 1, -1):
            dh[i] -= E[i] @ dh[i + 1]
        step = np.repeat(np.hstack([dh[:-1], dh[1:]]), 2, axis=0)
        dv = (self.var @ step[:, :, None])[:, :, 0]
        df = dv[:, 0] = -(g[:, 0] + (dv[:, 1:] * A).sum(axis=1)) / a
        dm = -Wg - (WF @ dv[:, :, None])[:, :, 0]
        dm -= (dm @ self.wt)[:, None]
        decrease = float(
            (
                self.wb @ ((gm * Wg).sum(axis=1) - (g * dv).sum(axis=1))
                + dh[-1] @ (1 / self.j[1:]) / mu
            )
            * mu
        )
        return df, dh, dm, decrease

    def optimize(self, name, mu0=0.006, mu1=1e-6):
        fac = 32 / pi
        mu = mu0
        it = 0
        while True:
            for loop in range(8 if self.fixed else 14):
                it += 1
                obj = self.objective(self.f, self.h)
                X = self.state(self.f, self.h, self.mats)

                def val(Y):
                    C = np.linalg.cholesky(Y)
                    return (
                        self.wb @ np.log(C.diagonal(axis1=1, axis2=2)).sum(axis=1) * 2
                    )

                pen = val(X)
                df, dh, dm, a = self.derivatives(X, mu)
                l = 1.0
                for m in range(40):
                    f = self.f + l * df
                    h = self.h + l * dh
                    mt = self.mats + l * dm
                    try:
                        Y = self.state(f, h, mt)
                        np.linalg.cholesky(Y - 0.18 * X)
                        ph = val(Y)
                        gain = self.objective(f, h) - obj + mu * (ph - pen)
                        if gain >= 0.02 * l * a - 1.0e-14:
                            break
                    except np.linalg.LinAlgError:
                        pass
                    l *= 0.5
                else:
                    print("stalled", a, mu, loop, flush=True)
                    break
                self.f, self.h, self.mats = f, h, mt
                if a < mu * 0.02 or l < 1.0e-7:
                    break
            print(
                "out",
                it,
                mu,
                loop,
                l,
                round(self.objective(f, h) * fac, 9),
                round(time.time() - self.now, 2),
                flush=True,
            )
            np.savez(
                name + ".npz",
                h=h,
                f=f,
                mt=mt,
                r=self.r,
                j=self.j,
                ts=self.ts,
                wt=self.wt,
            )
            if mu < mu1 * 1.001:
                break
            mu = max(mu * 0.4, mu1)


def low(L, h, f, r, ts):
    n = len(h) - 1
    j = 2 * np.arange(L) + 1
    y = np.diff(h, axis=0) / np.diff(r)[:, None]
    t = np.repeat(np.diag(ts)[None, :, :], 2 * n, axis=0)
    for i in range(2):
        u = h[i : n + i]
        t[i::2, 0, 1:] = u + r[i : n + i, None] * y
        t[i::2, 1:, 0] = u * j[1:]
    t[:, 0, 0] = f
    return t


def kernel(L, v):
    # v positive inverse on cells of width pi/(2*m)
    m = v.shape[1]
    d = ft.dct(v, axis=1) / (2 * m)
    d = d[:, : 2 * L] * np.sinc(np.arange(2 * L) / (2 * m))
    s = np.arange(L)
    a = d[:, abs(s[:, None] - s)]
    b = d[:, s[:, None] + s + 1]
    return a + b, a - b


def inter(g, K=16384):
    mt = g["mt"]
    m = mt.shape[1]
    wt = g.get("wt", np.ones(m) / m)
    x = 0.5 * pi * (np.arange(-1, m + 1) + 0.5) / m
    a = (1 - wt[0] * m) / np.cos(pi / (2 * m))
    t = x - a * 0.5 * np.sin(2 * x)
    u = 0.5 * pi * (np.arange(K) + 0.5) / K
    v = 1 / np.maximum(
        CubicSpline(t, np.pad(mt, ((0, 0), (1, 1)), mode="symmetric"), axis=1)(u),
        np.min(mt, axis=1)[:, None] * 0.8,
    )
    v *= np.mean(1 / v, axis=1)[:, None]
    return v


def cop(g, idx, m, a):
    L = len(g["ts"])
    n = len(g["f"]) // 2
    rr = Radial(1, L, m, bend=a)
    w = rr.wt
    x = 0.5 * pi * (np.arange(m) + 0.5) / m
    u = x - a * 0.5 * np.sin(2 * x)
    mt = g["mt"][idx]
    k = mt.shape[1]
    wt = g.get("wt", np.ones(k) / k)
    x = 0.5 * pi * (np.arange(-1, k + 1) + 0.5) / k
    a0 = (1 - wt[0] * k) / np.cos(pi / (2 * k))
    t = x - a0 * 0.5 * np.sin(2 * x)
    p = np.maximum(
        CubicSpline(t, np.pad(mt, ((0, 0), (1, 1)), mode="symmetric"), axis=1)(u),
        np.min(mt, axis=1)[:, None] * 0.8,
    )
    p /= (p @ w)[:, None]
    return rr, p


def ints(x):
    return np.round(B * x).astype("int64").tolist()


def approx(v, eps):
    """Truncate both cosine series. The exact polynomial test chooses the degree."""
    # truncated cosines, for v and p=1/v
    N = len(v)
    a = ft.dct(v) / (2 * N)
    b = ft.dct(1 / v) / (2 * N)
    for k in (
        8,
        12,
        18,
        24,
        32,
        48,
        64,
        96,
        128,
        192,
        256,
        384,
        512,
        768,
        1024,
        1536,
        2048,
        3072,
        4096,
        6144,
        8192,
        12288,
    ):
        if k >= N:
            break
        if (np.abs(a[k:]).sum() * b[0] + np.abs(b[k:]).sum() * a[0]) > np.sqrt(eps) * 2:
            continue
        u = ints(a[:k] * (1 + eps))
        w = ints(b[:k] / (1 + eps))
        try:
            poly(u, w, B)
            return [u, w]
        except ArithmeticError:
            pass
    raise ArithmeticError("cannot fit")


def bases(L):
    # H(u)=sum y_k*Fejer_L(2(u-u_k)) even. H Fourier ell= (1-l/L) mean y_k cos(2 l u_k).
    ell = np.arange(L)
    # weights y at 0:pi/L:pi.
    u = np.pi * ell / L
    A = (1 - ell / L)[:, None] * np.cos(2 * ell[:, None] * u) / L
    B = A - np.vstack([A[1:], np.zeros((1, L))])
    return B


class Collar:
    """Joint barrier for the profile and the two endpoint weights.
    y holds the lower entry adjustment, the spectral cap, and the even
    eigenvalues of a circulant matrix. The vector h gives increments to
    the old radial couplings. Each Newton step eliminates both angular
    multipliers, then the local profile variables, then the nodal h values.
    """

    def __init__(self, g, k, count=0):
        r = g["r"]
        f = g["f"]
        L = len(g["ts"])
        n = len(r) - 1
        self.L = L
        l = L - 1
        j = np.arange(1, 2 * L, 2)
        self.k = k
        self.q = q = Radial(
            k, L, len(g["wt"]), power=r[-k - 1 :], tt=g["ts"], bend=0.32
        )
        self.f = f[-2 * k :]
        self.h0 = g["h"][-k - 1 :]
        self.m0 = np.stack([g["mt"][-2 * k :]] * 2, axis=0)
        self.j = j[1:]
        self.r = r = r[-k - 1 :]
        dr = np.diff(r)
        self.wt = np.stack(
            [dr * (2 * r[:-1] + r[1:]) / 6, dr * (r[:-1] + 2 * r[1:]) / 6], axis=1
        ).ravel()
        self.wb = 0.1 * np.mean(self.wt) + 0.9 * self.wt
        mid = np.zeros(2 * k)
        width = np.full_like(mid, 0.002)
        self.d = d = np.repeat((1 - r[:-1]) / r[:-1], 2)
        if count == 0:
            count = L
        B = bases(count)[:, : (count // 2 + 1)].copy()
        B[:, 1 : (count + 1) // 2] *= 2
        B = np.pad(B, ((0, L - count), (0, 0)))
        self.B = B
        self.m = m = B.shape[1]
        self.mat = np.zeros((2 * k, 1 + 2 * l, 2 * l + 1 + m + 1))
        mat = self.mat
        mat[:, 0, 0] = 1
        mat[:, 1:L, 2 : 2 + m] = B[1:]
        mat[:, 1:, m + 2 :] = np.eye(2 * l)
        self.v = np.zeros((2 * k, 2 * l, 2 * l))
        for i in range(2):
            z = np.arange(l)
            self.v[i::2, z + l, z + i * l] = self.j
            self.v[i::2, z, z] = 1 - i - r[i : k + i, None] / dr[:, None]
            self.v[i::2, z, z + l] = i + r[i : k + i, None] / dr[:, None]
        self.obj = np.zeros((2 * k, m + 2))
        self.obj[:, 0] = 1
        self.obj[:, 2:] = (1 + d[:, None]) * ((1 / j) @ B)[None, :] - B[0]
        self.h = np.zeros((k + 1, l))
        self.yy = np.zeros_like(self.obj)
        self.yy[:, 0] = mid - width * 0.25
        self.yy[:, 1] = width * 0.5 / d
        self.yy[:, 2:] = self.yy[:, 1:2] / 2
        self.now = time.time()

    def value(self, h, y):
        return self.wt @ (y * self.obj).sum(axis=1) + h[-1] @ (1 / self.j)

    def test(self, h, y, mt, mu, full=False):
        L = self.L
        l = L - 1
        k = self.k
        inter = y[:, 2:]
        comp = y[:, 1:2] - inter
        if min(inter.min(), comp.min()) <= 0:
            return -np.inf
        pot = np.sum(np.log(inter) + np.log(comp), axis=1)
        q = self.q
        m = q.m
        G = H = 0
        self.locals = []
        # Separate angular weights at the two extremes of the profile range.
        for side in (0, 1):
            f = self.f + y[:, 0] + side * self.d * y[:, 1]
            X = q.state(f, self.h0 + h, mt[side])
            b = inter @ self.B[1:].T
            ext = q.c[:, 0][None, :, None] * (b @ q.s[:, 1:].T)[:, None, :]
            X[:, :m, m:] -= ext
            X[:, m:, :m] -= ext.transpose(0, 2, 1)
            try:
                chol = np.linalg.cholesky(X)
            except np.linalg.LinAlgError:
                if full:
                    raise
                return -np.inf
            pot += 2 * np.log(chol.diagonal(axis1=1, axis2=2)).sum(axis=1)
            if not full:
                continue
            Hprev = H
            Z = np.linalg.inv(X)
            Z = (Z + Z.transpose(0, 2, 1)) * 0.5
            M = (
                Z[:, :m, :m] ** 2
                + Z[:, m:, m:] ** 2
                + Z[:, :m, m:] ** 2
                + Z[:, m:, :m] ** 2
            )
            gm = -(
                np.diagonal(Z[:, :m, :m], axis1=1, axis2=2)
                + np.diagonal(Z[:, m:, m:], axis1=1, axis2=2)
            )
            Y = Z @ q.basis
            R = q.basis.T @ Y
            A = q.A
            B = q.B
            F = -2 * (Y[:, :m, A] * Y[:, :m, B] + Y[:, m:, A] * Y[:, m:, B])
            H = 2 * (
                R[:, A[:, None], A] * R[:, B[:, None], B]
                + R[:, A[:, None], B] * R[:, B[:, None], A]
            )
            g = 2 * R[:, A, B]

            W = np.linalg.inv(M)
            W = (W + W.transpose(0, 2, 1)) * 0.5
            u = W @ q.wt
            W -= u[:, :, None] * u[:, None, :] / (u @ q.wt)[:, None, None]
            WF = W @ F
            Wg = (W @ gm[:, :, None])[:, :, 0]
            H -= F.transpose(0, 2, 1) @ WF
            H = (H + H.transpose(0, 2, 1)) * 0.5
            g -= (F.transpose(0, 2, 1) @ Wg[:, :, None])[:, :, 0]

            self.mat[:, 0, 1] = side * self.d
            self.locals.append((WF, Wg, gm))
            H = Hprev + self.mat.transpose(0, 2, 1) @ H @ self.mat
            G += (self.mat.transpose(0, 2, 1) @ g[:, :, None])[:, :, 0]
        val = self.value(h, y) + mu * (self.wb @ pot)
        if not full:
            return val
        m = self.m + 2
        G[:, :m] -= (self.wt / self.wb / mu)[:, None] * self.obj
        G[:, 2:m] += -1 / inter + 1 / comp
        G[:, 1] -= np.sum(1 / comp, axis=1)
        id = np.arange(2, m)
        H[:, id, id] += 1 / inter**2 + 1 / comp**2
        H[:, 1, id] -= 1 / comp**2
        H[:, id, 1] -= 1 / comp**2
        H[:, 1, 1] += np.sum(1 / comp**2, axis=1)
        H = 0.5 * (H + H.transpose(0, 2, 1))
        V = np.linalg.solve(
            H[:, :m, :m], np.concatenate([G[:, :m, None], H[:, :m, m:]], axis=2)
        )
        # Eliminate the endpoint variables and solve a block tridiagonal system.
        Hv = H[:, m:, m:] - H[:, m:, :m] @ V[:, :, 1:]
        gv = G[:, m:] - (H[:, m:, :m] @ V[:, :, :1])[:, :, 0]
        vv = self.v
        n = k
        HH = (vv.transpose(0, 2, 1) @ Hv @ vv) * self.wb[:, None, None]
        gg = (vv.transpose(0, 2, 1) @ gv[:, :, None])[:, :, 0] * self.wb[:, None]
        HH = HH[::2] + HH[1::2]
        gg = gg[::2] + gg[1::2]
        D = np.zeros((n + 1, l, l))
        D[:-1] = HH[:, :l, :l]
        D[1:] += HH[:, l:, l:]
        E = HH[:, :l, l:]
        w = np.zeros_like(h)
        w[:-1] = -gg[:, :l]
        w[1:] -= gg[:, l:]
        w[-1] += 1 / self.j / mu
        dh = np.zeros_like(h)
        for i in range(1, n):
            D[i] = (D[i] + D[i].T) * 0.5
            mm = np.linalg.solve(D[i], np.column_stack([E[i], w[i]]))
            E0 = E[i].T
            D[i + 1] -= E0 @ mm[:, :l]
            w[i + 1] -= E0 @ mm[:, l]
            dh[i] = mm[:, l]
            E[i] = mm[:, :l]
        dh[n] = np.linalg.solve(D[n], w[n])
        for i in range(n - 1, 0, -1):
            dh[i] -= E[i] @ dh[i + 1]
        step = np.repeat(np.hstack([dh[:-1], dh[1:]]), 2, axis=0)
        dv = (self.v @ step[:, :, None])[:, :, 0]
        dy = -V[:, :, 0] - (V[:, :, 1:] @ dv[:, :, None])[:, :, 0]
        dec = -self.wb @ (
            (G[:, :m] * dy).sum(axis=1) + (G[:, m:] * dv).sum(axis=1)
        ) * mu + dh[-1] @ (1 / self.j)
        dm = np.zeros_like(mt)
        for side in (0, 1):
            WF, Wg, gm = self.locals[side]
            self.mat[:, 0, 1] = side * self.d
            step1 = self.mat @ np.hstack([dy, dv])[:, :, None]
            dm[side] = -Wg - (WF @ step1)[:, :, 0]
            dm[side] -= (dm[side] @ q.wt)[:, None]
            dec += mu * (self.wb @ ((gm * Wg).sum(axis=1)))
        return val, dh, dy, dm, dec

    def optimize(self, name, mu0=0.0001, mu1=6e-9):
        h = self.h
        y = self.yy
        mt = self.m0.copy()
        mu = mu0
        it = 0
        while True:
            for loop in range(16):
                it += 1
                val, dh, dy, dm, dec = self.test(h, y, mt, mu, True)
                step = 1.0
                while step > 1.0e-13:
                    if (
                        self.test(h + step * dh, y + step * dy, mt + step * dm, mu)
                        >= val + 0.03 * step * dec - 1e-15
                    ):
                        break
                    step *= 0.5
                h += step * dh
                y += step * dy
                mt += step * dm
                if dec < mu * 0.01 or step < 1.0e-12:
                    break
            f = (y * self.obj).sum(axis=1)
            print(
                it,
                mu,
                loop,
                step,
                round(self.value(h, y) * 32 / pi, 10),
                round(time.time() - self.now, 2),
                flush=True,
            )
            np.savez(
                name,
                mt=mt,
                h=h,
                y=y,
                f=f,
                B=self.B,
                u=y[:, 2:] @ self.B[1:].T,
                low=y[:, 0],
                high=y[:, 0] + y[:, 1] * self.d,
            )
            if mu < mu1 * 1.001:
                break
            mu = max(mu * 0.25, mu1)


def angles(a, L):
    y = a["y"][:, 2:]
    K = 2 * (y.shape[1] - 1)
    mat = ft.dct(y, axis=1, type=1) / K
    z = np.hstack([mat, mat[:, -2:0:-1]])
    return np.pad(z, ((0, 0), (0, L - K)))


def export(g, a, prefix, alpha, q0=B):
    n = len(g["r"]) - 1
    L = len(g["ts"])
    k = len(a["h"]) - 1
    assert g["r"][0] == 0 and g["r"][-1] == 1
    T = angles(a, L)
    ix = np.arange(L)
    proj = T * (1 - ix / L)
    b = proj - np.pad(proj[:, 1:], ((0, 0), (0, 1)))
    assert np.max(abs(a["u"] - b[:, 1:])) < 1e-10

    def ints(x):
        return np.rint(q0 * x).astype(np.int64).tolist()

    h = g["h"].copy()
    f = g["f"].copy()
    h[-k - 1 :] += a["h"]
    f[-2 * k :] += a["low"]
    data = dict(
        B=q0,
        r=ints(g["r"]),
        h=ints(h * alpha),
        ts=ints(g["ts"] * alpha),
        f=ints(f * alpha),
        poly=g["poly"],
        profile=[[] for _ in range(2 * (n - k))],
    )
    for i, (line, u) in enumerate(zip(T, a["y"][:, 1])):
        w = ints(line * alpha)
        w[0] += 500
        Y = int(round(u * q0 * alpha)) + 1000
        data["profile"].append([Y] + w)
    with gzip.GzipFile(prefix + ".json.gz", "wb", mtime=0) as out:
        out.write(json.dumps(data, separators=(",", ":")).encode())
    return data


def job(g, a, k=71):
    g["h"][-k - 1 :] += a["h"]
    g["f"][-2 * k :] += a["low"]
    L = len(g["ts"])
    T = low(L, g["h"], g["f"], g["r"], g["ts"])
    T[-2 * k :, 0, 1:] += a["u"]
    P = np.stack([T, T])
    P[1, -2 * k :, 0, 0] += a["high"] - a["low"]
    mt = np.tile(g["mt"], (2, 1, 1))
    mt[:, -2 * k :] = a["mt"]
    g["mt"] = np.concatenate(mt)
    f = g["f"].copy()
    f[-2 * k :] += a["f"] - a["low"]
    r, h, j = g["r"], g["h"], g["j"]
    d = np.diff(r)
    w = np.stack(
        [d * (2 * r[:-1] + r[1:]) / 6, d * (r[:-1] + 2 * r[1:]) / 6], 1
    ).ravel()
    area = 32 / pi * (w @ f + h[-1] @ (1 / j[1:]) + (g["ts"] / (2 * j**3)).sum())
    print("action", area, flush=True)
    return g, a, np.concatenate(P), area


def evalT(T, v, report=True):
    L = T.shape[1]
    X, Y = kernel(L, v)
    N = np.linalg.cholesky(X).transpose(0, 2, 1) @ T @ np.linalg.cholesky(Y)
    lam = np.linalg.svd(N, compute_uv=False)
    if report:
        peak = lam[:, 0].reshape(2, -1)
        print(
            "max",
            peak.max(),
            "above",
            np.where(peak > 1.000001),
            "tail",
            peak[:, -10:].round(7),
            flush=True,
        )
    return lam[:, 0]


def fit(g, TT, idx, m, a):
    """Refit a few outer multipliers with fixed T on a denser angular grid."""
    L = len(g["ts"])
    n = len(idx)
    T = TT[idx]
    rr, p = cop(g, idx, m, a)
    w = rr.wt
    B = rr.c @ T @ rr.s.T
    peak = np.linalg.svd(B / np.sqrt(p[:, :, None] * p[:, None, :]), compute_uv=False)[
        :, 0
    ]
    print("peaks", peak, flush=True)
    p *= (peak + 0.0001)[:, None]
    i = np.arange(m)
    X = np.zeros((n, 2 * m, 2 * m))
    X[:, :m, m:] = -B
    X[:, m:, :m] = -B.transpose(0, 2, 1)

    def update(p):
        X[:, i, i] = p
        X[:, m + i, m + i] = p

    def pen():
        U = np.linalg.cholesky(X)
        return 2 * np.log(np.diagonal(U, axis1=1, axis2=2)).sum(axis=1)

    for mu in [1.0e-4, 2.0e-5, 4.0e-6, 8.0e-7, 1.6e-7, 3.2e-8]:
        for k in range(10):
            update(p)
            old = pen()
            Z = np.linalg.inv(X)
            Z = (Z + Z.transpose(0, 2, 1)) * 0.5
            M = (
                Z[:, :m, :m] ** 2
                + Z[:, m:, m:] ** 2
                + Z[:, :m, m:] ** 2
                + Z[:, m:, :m] ** 2
            )
            gm = (
                -(
                    np.diagonal(Z[:, :m, :m], axis1=1, axis2=2)
                    + np.diagonal(Z[:, m:, m:], axis1=1, axis2=2)
                )
                + w[None, :] / mu
            )
            dm = -np.linalg.solve(M, gm[:, :, None])[:, :, 0]
            dec = -mu * (dm * gm).sum(axis=1)
            if dec.max() < mu * 0.02:
                break
            l = 1.0
            for _ in range(40):
                update(p + l * dm)
                try:
                    ph = pen()
                    if np.all(
                        -l * (dm @ w) + mu * (ph - old) >= l * dec * 0.05 - 1e-13
                    ):
                        break
                except np.linalg.LinAlgError:
                    pass
                l *= 0.5
            p += l * dm
        print(mu, k, l, (p @ w), flush=True)
    return p / (p @ w)[:, None]


def run(g, a, target, k=71):
    g, a, T, area = job(g, a, k)
    v = inter(g)
    lam = evalT(T, v)
    idx = np.where(lam > 1.00001)[0]
    if len(idx):
        print("refit", idx, flush=True)
        m = 204
        bend = 0.42
        p = fit(g, T, idx, m, bend)
        cand = inter(dict(mt=p, wt=Radial(1, len(g["ts"]), m, bend=bend).wt))
        new = evalT(T[idx], cand, False)
        v[idx] = np.where((new < lam[idx])[:, None], cand, v[idx])
        lam = evalT(T, v)
    ps = [approx(x, 1.5e-7) for x in v]
    print("poly", max(len(x) for x, y in ps), sum(len(x) for x, y in ps), flush=True)
    L = len(g["ts"])
    z = np.arange(L)
    c = np.array([(x + [0] * (2 * L))[: 2 * L] for x, y in ps]) / B
    X = c[:, abs(z[:, None] - z)]
    Y = c[:, z[:, None] + z + 1]
    N = np.linalg.cholesky(X + Y).transpose(0, 2, 1) @ T @ np.linalg.cholesky(X - Y)
    l = np.linalg.svd(N, compute_uv=False)[:, 0]
    print("peaks", l.max(), sorted(enumerate(l), key=lambda x: -x[1])[:5], flush=True)
    fac = 1 / (l.max() + 5.0e-8)
    print("predicted", area * fac, flush=True)
    g["poly"] = [[p, q] for p, q in zip(ps[:144], ps[144:])]
    g["h"][-k - 1 :] -= a["h"]
    g["f"][-2 * k :] -= a["low"]
    export(g, a, target, alpha=fac)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "prefix", help="output prefix for numerical data and certificate"
    )
    parser.add_argument("--search", action="store_true")
    parser.add_argument("--restart", action="store_true")
    args = parser.parse_args()
    prefix = args.prefix
    seed = "radial_grid"
    solution = "profile_grid"
    if args.restart:
        seed = prefix + "_radial"
        Radial(72, 76, 123, bend=0.32, power=1.8).optimize(seed, mu0=0.005, mu1=6e-6)
    g = dict(np.load(seed + ".npz", allow_pickle=False))
    for key in ["ts", "h", "f"]:
        g[key] *= 0.975
    if args.search or args.restart:
        solution = prefix + "_profile"
        model = Collar(g, 71, 76)
        model.optimize(solution, mu0=0.00012, mu1=5.0e-6)
        # Resume the barrier with a second schedule.
        a = dict(np.load(solution + ".npz", allow_pickle=False))
        model = Collar(g, 71, 76)
        model.m0 = a["mt"].copy()
        model.h = a["h"].copy()
        model.yy = a["y"].copy()
        model.optimize(solution, mu0=5.0e-6, mu1=4.0e-7)
    a = dict(np.load(solution + ".npz", allow_pickle=False))
    run(g, a, prefix)
    print("Check the generated file with check_profile.py.")


if __name__ == "__main__":
    main()
