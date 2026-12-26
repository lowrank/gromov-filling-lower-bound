"""Floating point search in the radial class with the pole term.

The unknowns are the knot values of h_j (j = 3, ..., 2L-1) and of the pole coefficient c,
the one-sided values of f, and one positive multiplier per angular node and radial
endpoint (the reciprocal weight), plus the point mass at the pole.  The action
    int r f dr + sum_j h_j(1)/j + (pi^2/8) c(1) + sum_j t_j/(2 j^3)
is maximized with a logarithmic barrier for the matrix inequalities of the angular
test; the diagonal coefficients t_j are fixed.

Implementation: one extra mode (index L) and one extra node (index m, weight 1/2):
  c[m, L] = 1,  s[a, L] = sqrt(2 wt_a) pi/4 (a < m),  T[0, L] = (r c)',  T[L, 0] = c.
Angular nodes: Gauss-Legendre on (0, pi/2) (bend < 0), because the integrands contain
sgn(sin u).  With --smooth the multiplier barrier is weighted by the node weights; the
stationary multipliers are then node values of one analytic function,
    nu p^2 - 2 m p - 2 Q(u) = 0,   Q = Q_e + |sin u| R,
which export_pole.py turns into weights of the form A + |sin u| E.

Usage (small example, about one minute):
  python3 -B search_pole.py 72 20 --power 2.4 --groups 0:240:-1 --smooth --mu1 1e-7 --out trial
  python3 -B polish_pole.py trial.npz trial_p
  python3 -B export_pole.py trial_p.npz trial
  python3 -B check_pole.py trial.json.gz
--groups takes START:NODES:BEND items; START is the first endpoint of the group
(negative values count from the end), BEND = -1 selects Gauss-Legendre nodes.
Nothing here is used in the proof.
"""
import argparse
import time
from math import pi

import numpy as np



def knots(n, power):
    return 1 - (1 - np.arange(n + 1) / n) ** power


def bandwidth(N):
    """Fixed diagonal coefficients t_j."""
    x = np.full(N, 0.45)
    ts = [0, 0.49, 0.43, 0.466, 0.44, 0.453, 0.448, 0.451, 0.449]
    x[: min(N, len(ts))] = ts[:N]
    return x


class Group:
    def __init__(self, idx, m, bend, L, smooth=False):
        self.idx = np.asarray(idx)
        self.m0 = m
        self.m = m + 1
        self.bend = bend
        if bend < 0:
            # Gauss-Legendre nodes on (0, pi/2): accurate for integrands that are smooth
            # on the closed quarter period but not periodic (those with sgn(sin u))
            x, wq = np.polynomial.legendre.leggauss(m)
            u = 0.25 * pi * (x + 1)
            w0 = 0.5 * wq
        else:
            t = 0.5 * pi * (np.arange(m) + 0.5) / m
            w0 = (1 - bend * np.cos(2 * t)) / m
            u = t - bend * 0.5 * np.sin(2 * t)
        self.u = u
        j = np.arange(1, 2 * L, 2)
        self.wt = np.r_[w0, 0.5]
        self.c = np.zeros((m + 1, L + 1))
        self.s = np.zeros((m + 1, L + 1))
        self.c[:m, :L] = np.sqrt(2 * w0[:, None]) * np.cos(u[:, None] * j)
        self.s[:m, :L] = np.sqrt(2 * w0[:, None]) * np.sin(u[:, None] * j)
        self.c[m, L] = 1.0
        self.s[:m, L] = np.sqrt(2 * w0) * pi / 4
        self.p0 = 1.0 / self.wt.sum()
        # Extra barrier weights: the multiplier barrier becomes 2 m sum_a wt_a log p_a, so that
        # the stationary multipliers are the node values of ONE analytic function,
        #   nu p^2 - 2 m p - 2 Q(u) = 0   (no dependence on the node weights).
        self.theta = np.zeros(m + 1)
        if smooth:
            self.theta[:m] = 2 * (m * w0 - 1)
        self.mats = np.full((len(self.idx), m + 1), self.p0)


class RadialDelta:
    def __init__(self, r, L, spec, ts=None, pin=(0, 1), smooth=False):
        self.smooth = smooth
        self.r = r = np.asarray(r, dtype=float)
        self.n = n = len(r) - 1
        self.L = L
        self.Lx = Lx = L + 1
        self.j = j = np.arange(1, 2 * L, 2)
        ts = bandwidth(L) if ts is None else ts
        self.ts = np.r_[ts, 0.0]
        self.ext = (ts / (2 * j**3)).sum()
        self.colf = np.r_[j[1:], 1.0]            # T[k,0] = colf * h
        self.aw = np.r_[1 / j[1:], pi**2 / 8]    # action weight of h(1)
        self.pin = list(pin)                     # knots where the pole coefficient is zero
        starts = [s[0] for s in spec] + [2 * n]
        self.groups = [Group(np.arange(starts[i], starts[i + 1]), spec[i][1], spec[i][2], L, smooth)
                       for i in range(len(spec))]
        dr = np.diff(r)
        self.w = np.column_stack([dr * (2 * r[:-1] + r[1:]) / 6, dr * (r[:-1] + 2 * r[1:]) / 6]).ravel()
        self.wb = (np.mean(self.w) + self.w) * 0.5
        self.diff = np.empty((2 * n, 2))
        self.diff[::2, 0] = 1 - r[:-1] / dr
        self.diff[::2, 1] = r[:-1] / dr
        self.diff[1::2, 0] = -r[1:] / dr
        self.diff[1::2, 1] = 1 + r[1:] / dr
        l = Lx - 1
        self.var = np.zeros((2 * n, 1 + 2 * l, 2 * l))
        for a in range(2):
            id = np.arange(l)
            self.var[:, id + 1, a * l + id] = self.diff[:, a, None]
            self.var[a::2, id + 1 + l, a * l + id] = self.colf
        self.A = np.r_[np.zeros(Lx, int), np.full(Lx - 1, Lx, int)]
        self.B = np.r_[Lx + np.arange(Lx), np.arange(1, Lx)]
        self.f = np.zeros(2 * n)
        self.h = np.zeros((n + 1, l))

    def objective(self, f, h):
        return float(f @ self.w + h[-1] @ self.aw + self.ext)

    def matrices(self, f, h):
        Lx = self.Lx
        n = self.n
        l = Lx - 1
        U = self.diff[:, 0, None] * np.repeat(h[:-1], 2, axis=0) + self.diff[:, 1, None] * np.repeat(h[1:], 2, axis=0)
        V = np.stack((h[:-1], h[1:]), axis=1).reshape(-1, l) * self.colf
        T = np.zeros((2 * n, Lx, Lx))
        i = np.arange(Lx)
        T[:, i, i] = self.ts
        T[:, 0, 0] += f
        T[:, 0, 1:] = U
        T[:, 1:, 0] = V
        return T

    @staticmethod
    def core(G, p, T):
        if p.min() <= 0:
            raise np.linalg.LinAlgError("nonpositive multiplier")
        ip = 1.0 / p
        Y1 = ip[:, :, None] * G.c[None]
        Y2 = ip[:, :, None] * G.s[None]
        C = G.c.T @ Y1
        S = G.s.T @ Y2
        Lc = np.linalg.cholesky(C)
        Ls = np.linalg.cholesky(S)
        N = Lc.transpose(0, 2, 1) @ T @ Ls
        return ip, Y1, Y2, C, S, Lc, Ls, N

    def logdets(self, T, mats):
        tot = 0.0
        Lx = self.Lx
        for G, p in zip(self.groups, mats):
            ip, Y1, Y2, C, S, Lc, Ls, N = self.core(G, p, T[G.idx])
            ch = np.linalg.cholesky(np.eye(Lx) - N.transpose(0, 2, 1) @ N)
            ld = ((2 + G.theta) * np.log(p)).sum(axis=1) + 2 * np.log(ch.diagonal(axis1=1, axis2=2)).sum(axis=1)
            tot += self.wb[G.idx] @ ld
        return tot

    def derivatives(self, T, mats, mu):
        L = self.Lx
        n = self.n
        nloc = 2 * L - 1
        H = np.empty((2 * n, nloc, nloc))
        g = np.empty((2 * n, nloc))
        loc = []
        first = 0.0
        A, B = self.A, self.B
        I2 = np.eye(2 * L)
        lo = np.empty(2 * n)
        for G, p in zip(self.groups, mats):
            m = G.m
            idx = G.idx
            ne = len(idx)
            Tg = T[idx]
            ip, Y1, Y2, C, S, Lc, Ls, N = self.core(G, p, Tg)
            Sig = np.zeros((ne, 2 * L, 2 * L))
            Sig[:] = I2
            Sig[:, :L, L:] = -N
            Sig[:, L:, :L] = -N.transpose(0, 2, 1)
            lo[idx] = np.linalg.eigvalsh(Sig)[:, 0]
            Si = np.linalg.inv(Sig)
            Si = (Si + Si.transpose(0, 2, 1)) * 0.5
            TL = np.zeros((ne, 2 * L, 2 * L))
            TL[:, :L, L:] = Tg @ Ls
            TL[:, L:, :L] = Tg.transpose(0, 2, 1) @ Lc
            K = TL @ Si @ TL.transpose(0, 2, 1)
            K[:, :L, L:] += Tg
            K[:, L:, :L] += Tg.transpose(0, 2, 1)
            K = (K + K.transpose(0, 2, 1)) * 0.5
            Gm = np.zeros((ne, 2 * L, 2 * L))
            Gm[:, :L, :L] = C
            Gm[:, L:, L:] = S
            KG = K @ Gm
            A1 = KG.copy()
            A1[:] += I2
            Ytop = Y1 @ A1[:, :L, :]
            Ybot = Y2 @ A1[:, L:, :]
            R = Gm + Gm @ KG
            R = (R + R.transpose(0, 2, 1)) * 0.5
            Z11 = Y1 @ K[:, :L, :L] @ Y1.transpose(0, 2, 1)
            Z22 = Y2 @ K[:, L:, L:] @ Y2.transpose(0, 2, 1)
            Z12 = Y1 @ K[:, :L, L:] @ Y2.transpose(0, 2, 1)
            ii = np.arange(m)
            Z11[:, ii, ii] += ip
            Z22[:, ii, ii] += ip
            gm = -(Z11[:, ii, ii] + Z22[:, ii, ii]) - G.theta * ip
            Z12 **= 2
            M = Z11**2 + Z22**2 + Z12 + Z12.transpose(0, 2, 1)
            M[:, ii, ii] += G.theta * ip**2
            del Z11, Z22, Z12
            F = -2 * (Ytop[:, :, A] * Ytop[:, :, B] + Ybot[:, :, A] * Ybot[:, :, B])
            Hg = 2 * (R[:, A[:, None], A] * R[:, B[:, None], B] + R[:, A[:, None], B] * R[:, B[:, None], A])
            gg = 2 * R[:, A, B]
            gg[:, 0] -= self.w[idx] / self.wb[idx] / mu
            W = np.linalg.inv(M)
            del M
            W = (W + W.transpose(0, 2, 1)) * 0.5
            u = W @ G.wt
            W -= u[:, :, None] * u[:, None, :] / (u @ G.wt)[:, None, None]
            WF = W @ F
            Wg = (W @ gm[:, :, None])[:, :, 0]
            Hg -= F.transpose(0, 2, 1) @ WF
            Hg = (Hg + Hg.transpose(0, 2, 1)) * 0.5
            gg -= (F.transpose(0, 2, 1) @ Wg[:, :, None])[:, :, 0]
            H[idx] = Hg
            g[idx] = gg
            loc.append((WF, Wg))
            first += self.wb[idx] @ (gm * Wg).sum(axis=1)
        vv = self.var[:, 1:, :]
        a = H[:, 0, 0].copy()
        Arow = H[:, 0, 1:].copy()
        Hv = H[:, 1:, 1:] - Arow[:, :, None] * Arow[:, None, :] / a[:, None, None]
        gv = g[:, 1:] - g[:, 0, None] * Arow / a[:, None]
        HH = (vv.transpose(0, 2, 1) @ Hv @ vv) * self.wb[:, None, None]
        gg = (vv.transpose(0, 2, 1) @ gv[:, :, None])[:, :, 0] * self.wb[:, None]
        HH = HH[::2] + HH[1::2]
        gg = gg[::2] + gg[1::2]
        l = L - 1
        D = np.zeros((n + 1, l, l))
        D[:-1] = HH[:, :l, :l]
        D[1:] += HH[:, l:, l:]
        E = HH[:, :l, l:].copy()
        w = np.zeros_like(self.h)
        w[:-1] = -gg[:, :l]
        w[1:] -= gg[:, l:]
        w[-1] += self.aw / mu
        d = l - 1                      # index of the pole coefficient inside a knot block
        for k in self.pin:
            D[k][d, :] = 0
            D[k][:, d] = 0
            D[k][d, d] = 1
            w[k][d] = 0
            if k < n:
                E[k][d, :] = 0
            if k > 0:
                E[k - 1][:, d] = 0
        Eu = E.copy()                  # coupling between knot i and i+1 (upper block)
        dh = np.zeros_like(w)
        for i in range(0, n):
            D[i] = (D[i] + D[i].T) * 0.5
            Mi = np.linalg.solve(D[i], np.column_stack([Eu[i], w[i]]))
            E0 = Eu[i].T
            D[i + 1] -= E0 @ Mi[:, :l]
            w[i + 1] -= E0 @ Mi[:, l]
            dh[i] = Mi[:, l]
            E[i] = Mi[:, :l]
        dh[n] = np.linalg.solve(D[n], w[n])
        for i in range(n - 1, -1, -1):
            dh[i] -= E[i] @ dh[i + 1]
        step = np.repeat(np.hstack([dh[:-1], dh[1:]]), 2, axis=0)
        dv = (self.var @ step[:, :, None])[:, :, 0]
        df = dv[:, 0] = -(g[:, 0] + (dv[:, 1:] * Arow).sum(axis=1)) / a
        dms = []
        for G, (WF, Wg) in zip(self.groups, loc):
            dm = -Wg - (WF @ dv[G.idx][:, :, None])[:, :, 0]
            dm -= (dm @ G.wt)[:, None] / G.wt.sum()
            dms.append(dm)
        decrease = float((first - self.wb @ (g * dv).sum(axis=1) + dh[-1] @ self.aw / mu) * mu)
        return df, dh, dms, decrease, lo

    def save(self, name):
        d = dict(h=self.h, f=self.f, r=self.r, j=self.j, ts=self.ts,
                 starts=np.array([G.idx[0] for G in self.groups]),
                 ms=np.array([G.m0 for G in self.groups]),
                 bends=np.array([G.bend for G in self.groups]), pin=np.array(self.pin),
                 smooth=np.array(int(self.smooth)))
        for i, G in enumerate(self.groups):
            d["mt%d" % i] = G.mats
            d["wt%d" % i] = G.wt
            d["u%d" % i] = G.u
        np.savez(name + ".npz", **d)

    def load(self, path):
        g = np.load(path)
        self.f, self.h = g["f"].copy(), g["h"].copy()
        for i, G in enumerate(self.groups):
            G.mats = g["mt%d" % i].copy()

    def optimize(self, name, mu0=5e-3, mu1=1e-6, inner=200, shrink=0.7, trust=0.5, tol=3e-4, log=print):
        fac = 32 / pi
        mu = mu0
        it = 0
        t0 = time.time()
        good = None
        while True:
            nrec = 0
            loop = 0
            lam = 1.0
            lo = np.zeros(1)
            while loop < inner:
                loop += 1
                it += 1
                mats = [G.mats for G in self.groups]
                obj = self.objective(self.f, self.h)
                T0 = self.matrices(self.f, self.h)
                pen = self.logdets(T0, mats)
                df, dh, dms, a, lo = self.derivatives(T0, mats, mu)
                bad = (not np.isfinite(a)) or a < 0
                lam = 1.0
                ok = False
                if not bad:
                    for _ in range(30):
                        f = self.f + lam * df
                        h = self.h + lam * dh
                        mt = [m0 + lam * dm for m0, dm in zip(mats, dms)]
                        try:
                            T1 = self.matrices(f, h)
                            self.logdets(T1 - trust * T0, [x - trust * y for x, y in zip(mt, mats)])
                            gain = self.objective(f, h) - obj + mu * (self.logdets(T1, mt) - pen)
                            if gain >= 0.02 * lam * a - 1.0e-14:
                                ok = True
                                break
                        except np.linalg.LinAlgError:
                            pass
                        lam *= 0.5
                if bad or not ok or lam < 1e-4:
                    if ok and lam >= 1e-9:
                        self.f, self.h = f, h
                        for G, x in zip(self.groups, mt):
                            G.mats = x
                    nrec += 1
                    if nrec > 6:
                        log("giving up at this mu", mu, "a", a, "lam", lam)
                        break
                    if good is not None and nrec > 2:
                        log("restoring the last converged state and stopping at mu", mu)
                        self.f, self.h = good[0].copy(), good[1].copy()
                        for G, x in zip(self.groups, good[2]):
                            G.mats = x.copy()
                        self.save(name)
                        return
                    e = 2e-4
                    self.f = (1 - e) * self.f
                    self.h = (1 - e) * self.h
                    for G in self.groups:
                        G.mats = (1 - e) * G.mats + e * G.p0
                    continue
                self.f, self.h = f, h
                for G, x in zip(self.groups, mt):
                    G.mats = x
                if a < mu * tol:
                    break
            log("out", it, "mu %.2e" % mu, "inner", loop, "lam %.3g" % lam, "rec", nrec,
                "obj %.9f" % (self.objective(self.f, self.h) * fac),
                "pole c(1) %.5f" % self.h[-1, -1],
                "core mineig %.1e/%.1e" % (lo.min(), np.median(lo)), "t %.0f" % (time.time() - t0))
            self.save(name)
            if nrec == 0:
                good = (self.f.copy(), self.h.copy(), [G.mats.copy() for G in self.groups])
            if mu < mu1 * 1.001:
                break
            mu = max(mu * shrink, mu1)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("n", type=int)
    p.add_argument("L", type=int)
    p.add_argument("--power", type=float, default=1.8)
    p.add_argument("--groups", type=str, required=True)
    p.add_argument("--mu0", type=float, default=5e-3)
    p.add_argument("--mu1", type=float, default=1e-6)
    p.add_argument("--inner", type=int, default=200)
    p.add_argument("--shrink", type=float, default=0.7)
    p.add_argument("--trust", type=float, default=0.5)
    p.add_argument("--tol", type=float, default=3e-4)
    p.add_argument("--no-pole", action="store_true", help="pin the pole coefficient at every knot")
    p.add_argument("--split", type=str, default=None,
                   help="K:Q appends K knots at 1-(1-r)*Q^i after the last interior knot")
    p.add_argument("--mesh", type=str, default=None, help="npy file with the knots (overrides n, power, split)")
    p.add_argument("--tscale", type=float, default=1.0, help="scale of the diagonal coefficients t_j, j>1")
    p.add_argument("--tfile", type=str, default=None, help="npy file with the diagonal coefficients")
    p.add_argument("--start", default=None)
    p.add_argument("--smooth", action="store_true", help="node-weighted multiplier barrier (analytic multipliers)")
    p.add_argument("--out", required=True)
    a = p.parse_args()
    r = knots(a.n, a.power)
    if a.split:
        K, Q = a.split.split(":")
        K, Q = int(K), float(Q)
        d = 1 - r[-2]
        r = np.r_[r[:-1], [1 - d * Q**i for i in range(1, K + 1)], 1.0]
    if a.mesh:
        r = np.load(a.mesh)
    nn = len(r) - 1
    spec = []
    for item in a.groups.split(","):
        s, m, b = item.split(":")
        s = int(s)
        spec.append((s if s >= 0 else 2 * nn + s, int(m), float(b)))
    pin = list(range(nn + 1)) if a.no_pole else [0, 1]
    ts = bandwidth(a.L) * a.tscale
    if a.tfile:
        ts = np.load(a.tfile)
    R = RadialDelta(r, a.L, spec, ts=ts, pin=pin, smooth=a.smooth)
    if a.start:
        R.load(a.start)
    R.optimize(a.out, a.mu0, a.mu1, inner=a.inner, shrink=a.shrink, trust=a.trust, tol=a.tol,
               log=lambda *x: print(*x, flush=True))


if __name__ == "__main__":
    main()
