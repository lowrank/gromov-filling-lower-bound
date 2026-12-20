"""Search for radial Fourier certificates. This is outside the trusted checker.
Run with a single BLAS thread. All generated files must pass issue163_radial.py.
"""

import json, gzip
from issue163_radial import poly, report
import scipy.fft as ft
from scipy.interpolate import CubicSpline
import numpy as np, sys, time
from math import pi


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


def specs(g, v, log=True):
    f = g["f"]
    r = g["r"]
    h = g["h"]
    ts = g["ts"]
    L = len(ts)
    n = len(f)
    T = low(L, h, f, r, ts)
    W, Z = kernel(L, v)
    test = np.linalg.cholesky(W).transpose(0, 2, 1) @ T @ np.linalg.cholesky(Z)
    lamb = np.linalg.svd(test, compute_uv=False)[:, :3]
    # residual if adjust f
    D = np.linalg.inv(W)
    E = np.linalg.inv(Z)
    q = np.concatenate(
        [
            np.concatenate([D, -T], axis=2),
            np.concatenate([-T.transpose(0, 2, 1), E], axis=2),
        ],
        axis=1,
    )
    ix = [0, L]
    iy = np.setdiff1d(np.arange(2 * L), ix)
    H = q[:, iy[:, None], iy]
    F = q[:, ix, :][:, :, iy]
    A = q[:, ix, :][:, :, ix] - F @ np.linalg.inv(H) @ F.transpose(0, 2, 1)
    UU = np.min(np.linalg.eigvalsh(H), axis=1)
    VV = A[:, [0, 1], [0, 1]].min(axis=1)
    gain = A[:, 0, 1] + np.sqrt(np.maximum(A[:, 0, 0] * A[:, 1, 1], 0))
    if log:
        w = Radial(n // 2, L, L)
        dr = np.diff(r)
        w.w = np.column_stack(
            [dr * (2 * r[:-1] + r[1:]) / 6, dr * (r[:-1] + 2 * r[1:]) / 6]
        ).ravel()
        print(
            "objective",
            32 / pi * w.objective(f, h),
            "worst",
            np.max(lamb[:, 0]),
            "worst2",
            np.max(lamb[:, 1]),
            "invalid",
            sum((UU <= 0) | (VV <= 0)),
            flush=True,
        )
        for i in list(range(0, n, 30)) + list(range(n - 9, n)):
            print(
                i,
                round(r[(i + 1) // 2], 6),
                lamb[i].round(7),
                np.round([1 / v[i, 0], UU[i], VV[i], gain[i]], 8),
                flush=True,
            )
    return lamb, UU, VV, gain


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


def polish(g, idx, m, a):
    """Refit a few outer multipliers with fixed T on a denser angular grid."""
    L = len(g["ts"])
    n = len(idx)
    T = low(L, g["h"], g["f"], g["r"], g["ts"])[idx]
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


B = 1 << 43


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


def cert(g, v, name, eps=2.0e-6, pad=3.0e-6):
    l, U, V, gain = specs(g, v, False)
    print("raw", l[:, 0].max(), np.where(l[:, 0] >= 1)[0], flush=True)
    ps = [approx(a, eps) for a in v]
    print("polys", max(len(u) for u, w in ps), sum(len(u) for u, w in ps), flush=True)
    # Predict a safe common scaling from the rounded cosine moments.
    # Only the separate, integer checker verifies this choice.
    L = len(g["ts"])
    K = v.shape[1]
    a = np.array([(u + [0] * (2 * L))[: 2 * L] for u, w in ps], float) / B
    va = ft.idct(a * (2 * K) / np.sinc(np.arange(2 * L) / (2 * K)), n=K, axis=1)
    l, U, V, gain = specs(g, va, False)
    print("spectrum", l[:, 0].max(), np.where(l[:, 0] >= 1)[0], flush=True)
    fac = 1 / (l[:, 0].max() + pad)

    c = {
        "B": B,
        "r": ints(g["r"]),
        "h": ints(g["h"] * fac),
        "ts": ints(g["ts"] * fac),
        "f": ints(g["f"] * fac),
        "poly": ps,
    }
    with gzip.open(name + ".json.gz", "wt") as o:
        json.dump(c, o, separators=(",", ":"))


def generate(name, out, tail=2, cost=0.003):
    g = dict(np.load(name + ".npz"))
    v = inter(g)
    if tail:
        g["f"][-tail:] -= cost
        idx = np.arange(len(g["f"]) - tail, len(g["f"]))
        m = len(g["ts"]) * 3
        p = polish(g, idx, m, 0.42)
        v[-tail:] = inter(dict(mt=p, wt=Radial(1, len(g["ts"]), m, bend=0.42).wt))
    l, U, V, gain = specs(g, v)
    sel = (l[:, 0] > 0.999995) & (U > 0) & (V > 1.0e-4)
    g["f"][sel] += gain[sel] - 8.0e-6
    cert(g, v, out)


def refine(name, out, k, pieces, mu0):
    g = dict(np.load(name + ".npz"))
    L = len(g["ts"])
    m = g["mt"].shape[1]
    w = g["wt"]
    a = (1 - w[0] * m) / np.cos(pi / (2 * m))
    n = k * pieces

    def div(y):
        t = np.linspace(0, 1, pieces + 1).reshape((1, -1) + (1,) * (y.ndim - 1))
        res = y[-k - 1 : -1, None] * (1 - t) + y[-k:, None] * t
        return np.concatenate([res[:, :-1].reshape((n,) + y.shape[1:]), y[-1:]])

    def ref(y):
        t = np.linspace(0, 1, pieces + 1).reshape((1, -1) + (1,) * (y.ndim - 1))
        res = y[-2 * k :: 2, None] * (1 - t) + y[-2 * k + 1 :: 2, None] * t
        return np.stack([res[:, :-1], res[:, 1:]], axis=2).reshape(
            (2 * n,) + y.shape[1:]
        )

    r = Radial(n, L, m, power=div(g["r"]), bend=a, tt=g["ts"])
    r.h = div(g["h"])
    r.f = ref(g["f"])
    r.mats = ref(g["mt"])
    obj0 = r.objective(r.f, r.h)
    r.optimize(out + "tail", mu0=mu0, mu1=4e-6)
    print("gain", 32 / pi * (r.objective(r.f, r.h) - obj0))
    for x, y, j in [
        ("f", r.f, 2 * k),
        ("mt", r.mats, 2 * k),
        ("h", r.h, k + 1),
        ("r", r.r, k + 1),
    ]:
        g[x] = np.concatenate([g[x][:-j], y])
    np.savez(out + ".npz", **g)


def run(size, out, reuse=False):
    if size == 60:
        if not reuse:
            Radial(60, 56, 96, bend=0.35).optimize(out, mu1=3.0e-6)
        generate(out, out, 4, 0.003)
    elif size == 72:
        if not reuse:
            Radial(72, 76, 123, bend=0.32, power=1.8).optimize(
                out, mu0=0.005, mu1=6.0e-6
            )
        generate(out, out, 3, 0.004)
    elif size == 98:
        if not reuse:
            Radial(90, 96, 157, bend=0.32).optimize(out + "_base", mu1=2.4576e-5)
            refine(out + "_base", out, 4, 3, 4.0e-5)
        generate(out, out, 0, 0.0)
    else:
        raise ValueError(size)
    report(out + ".json.gz")


if __name__ == "__main__":
    if len(sys.argv) < 3:
        raise SystemExit("supply 60, 72 or 98 and an output prefix")
    run(int(sys.argv[1]), sys.argv[2], len(sys.argv) > 3 and sys.argv[3] == "reuse")
