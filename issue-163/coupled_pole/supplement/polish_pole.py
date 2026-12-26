"""Re-center the multipliers of a pole-class solution at FIXED radial data.

For each endpoint the multipliers maximize the concave function
    phi(p) = 2 m sum_a wt_a log p_a + 2 log p_pole + log det(I - N^T N)(p),   sum_a wt_a p_a = 1,
(the smooth barrier of search_pole.py).  At the maximum
    nu p_a^2 - 2 m p_a - 2 Q(u_a) = 0
with ONE constant nu, so the multipliers are the node values of the analytic function
(m + sqrt(m^2 + 2 nu Q(u)))/nu and can be exported (export_pole.py).

Usage: polish_pole.py SOLUTION.npz OUT [--scale S --iters N]
Floating point only.
"""
import argparse
import time

import numpy as np

from search_pole import RadialDelta


def phi(R, G, p, Tg):
    ip, Y1, Y2, C, S, Lc, Ls, N = R.core(G, p, Tg)
    ch = np.linalg.cholesky(np.eye(R.Lx) - N.transpose(0, 2, 1) @ N)
    return ((2 + G.theta) * np.log(p)).sum(axis=1) + 2 * np.log(ch.diagonal(axis1=1, axis2=2)).sum(axis=1)


def step(R, G, p, Tg):
    """Newton direction of phi on the mass constraint, its predicted gain and the core eigenvalue."""
    L = R.Lx
    ne, m = p.shape
    ip, Y1, Y2, C, S, Lc, Ls, N = R.core(G, p, Tg)
    I2 = np.eye(2 * L)
    Sig = np.zeros((ne, 2 * L, 2 * L))
    Sig[:] = I2
    Sig[:, :L, L:] = -N
    Sig[:, L:, :L] = -N.transpose(0, 2, 1)
    lo = np.linalg.eigvalsh(Sig)[:, 0]
    Si = np.linalg.inv(Sig)
    Si = (Si + Si.transpose(0, 2, 1)) * 0.5
    TL = np.zeros((ne, 2 * L, 2 * L))
    TL[:, :L, L:] = Tg @ Ls
    TL[:, L:, :L] = Tg.transpose(0, 2, 1) @ Lc
    K = TL @ Si @ TL.transpose(0, 2, 1)
    K[:, :L, L:] += Tg
    K[:, L:, :L] += Tg.transpose(0, 2, 1)
    K = (K + K.transpose(0, 2, 1)) * 0.5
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
    W = np.linalg.inv(M)
    W = (W + W.transpose(0, 2, 1)) * 0.5
    u = W @ G.wt
    W -= u[:, :, None] * u[:, None, :] / (u @ G.wt)[:, None, None]
    dm = -(W @ gm[:, :, None])[:, :, 0]
    gain = -0.5 * (gm * dm).sum(axis=1)
    return dm, gain, lo


def center(R, T, iters=30, tol=1e-13, log=print, chunk=48, quad=1e-5):
    t0 = time.time()
    for gi, G in enumerate(R.groups):
        for a in range(0, len(G.idx), chunk):
            sl = slice(a, a + chunk)
            idx = G.idx[sl]
            Tg = T[idx]
            p = G.mats[sl].copy()
            p /= (p @ G.wt)[:, None]
            val = phi(R, G, p, Tg)
            active = np.ones(len(idx), bool)
            prev = np.full(len(idx), np.inf)
            stall = np.zeros(len(idx), int)
            for it in range(iters):
                if not active.any():
                    break
                dm, gain, lo = step(R, G, p[active], Tg[active])
                where = np.where(active)[0]
                for k, e in enumerate(where):
                    if not np.isfinite(gain[k]) or gain[k] < tol:
                        active[e] = False
                        continue
                    if gain[k] < quad and gain[k] > 0.25 * prev[e]:
                        stall[e] += 1
                        if stall[e] > 2:
                            active[e] = False
                            continue
                    prev[e] = gain[k]
                    lam = 1.0
                    ok = False
                    for _ in range(40):
                        q = p[e] + lam * dm[k]
                        if q.min() > 0:
                            try:
                                v = phi(R, G, q[None], Tg[e][None])[0]
                                # near the maximum the values cannot resolve the gain: accept feasible full steps
                                if np.isfinite(v) and (gain[k] < quad or v >= val[e] + 0.1 * lam * gain[k] - 1e-12 * abs(val[e])):
                                    ok = True
                                    break
                            except np.linalg.LinAlgError:
                                pass
                        lam *= 0.5
                    if not ok:
                        active[e] = False
                        continue
                    p[e] = q
                    val[e] = v
            G.mats[sl] = p
            dm, gain, lo = step(R, G, p, Tg)
            log("group %d endpoints %d-%d: remaining gain max %.2e, core mineig min %.2e, t %.0f" % (
                gi, idx[0], idx[-1], gain.max(), lo.min(), time.time() - t0))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("solution")
    ap.add_argument("out")
    ap.add_argument("--scale", type=float, default=1.0, help="factor applied to the radial data first")
    ap.add_argument("--iters", type=int, default=80)
    ap.add_argument("--tol", type=float, default=1e-17)
    a = ap.parse_args()
    g = np.load(a.solution)
    spec = [(int(s), int(m), float(b)) for s, m, b in zip(g["starts"], g["ms"], g["bends"])]
    L = len(g["ts"]) - 1
    R = RadialDelta(g["r"], L, spec, ts=g["ts"][:L] * a.scale, pin=tuple(g["pin"].tolist()), smooth=True)
    R.load(a.solution)
    R.f *= a.scale
    R.h *= a.scale
    T = R.matrices(R.f, R.h)
    print("objective %.9f" % (R.objective(R.f, R.h) * 32 / np.pi), flush=True)
    center(R, T, a.iters, a.tol, log=lambda *x: print(*x, flush=True))
    R.save(a.out)


if __name__ == "__main__":
    main()
