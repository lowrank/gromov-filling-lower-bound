"""Convert a polished solution of search_pole.py into an integer certificate for check_pole.py.

The weights are built analytically from the dual matrices of the solution:
    multiplier  p(u) = (a + sqrt(a^2 + 2 nu Q(u))) / nu,   Q(u) = Q_e(u) + |sin u| R(u),
with even cosine polynomials Q_e, R of degree < 2L.  Both p and 1/p are then written as
A(u) + |sin u| E(u) with rapidly converging even cosine series A, E, which are truncated
and rounded.  The radial data are scaled by a factor slightly below one, chosen from a
floating point replay of the matrix tests.

Usage: export_pole.py SOLUTION.npz PREFIX      (writes PREFIX.json.gz)
Exploratory driver: only check_pole.py decides validity.
"""
import argparse
import gzip
import json
from math import pi

import numpy as np
import scipy.fft as ft

from search_pole import RadialDelta

B = 2**50


def load(path):
    g = np.load(path)
    spec = [(int(s), int(m), float(b)) for s, m, b in zip(g["starts"], g["ms"], g["bends"])]
    L = len(g["ts"]) - 1
    R = RadialDelta(g["r"], L, spec, ts=g["ts"][:L], pin=tuple(g["pin"].tolist()), smooth=bool(g["smooth"]))
    R.load(path)
    return g, R, L


def kmats(R):
    """The two diagonal blocks of the dual matrix at every endpoint (lists per group)."""
    L = R.Lx
    T = R.matrices(R.f, R.h)
    out = []
    for G in R.groups:
        Tg = T[G.idx]
        ip, Y1, Y2, C, S, Lc, Ls, N = R.core(G, G.mats, Tg)
        ne = len(G.idx)
        Sig = np.zeros((ne, 2 * L, 2 * L))
        Sig[:] = np.eye(2 * L)
        Sig[:, :L, L:] = -N
        Sig[:, L:, :L] = -N.transpose(0, 2, 1)
        Si = np.linalg.inv(Sig)
        TL = np.zeros((ne, 2 * L, 2 * L))
        TL[:, :L, L:] = Tg @ Ls
        TL[:, L:, :L] = Tg.transpose(0, 2, 1) @ Lc
        K = TL @ Si @ TL.transpose(0, 2, 1)
        out.append((K[:, :L, :L], K[:, L:, L:]))
    return out


def qparts(R, L, x):
    """Q_e and |sin| R on the points x for every endpoint, the multiplier constant nu of
    each endpoint (from nu p^2 - 2 m p - 2 Q = 0 at the nodes) and the number of nodes."""
    j = R.j
    cx = np.cos(np.outer(x, j))
    sx = np.sin(np.outer(x, j))
    n2 = sum(len(G.idx) for G in R.groups)
    Qe = np.empty((n2, len(x)))
    SR = np.empty((n2, len(x)))
    nu = np.empty(n2)
    mm = np.empty(n2)
    spread = np.empty(n2)
    for G, (K11, K22) in zip(R.groups, kmats(R)):
        m = G.m0
        cn = np.cos(np.outer(G.u, j))
        sn = np.sin(np.outer(G.u, j))
        for e, i in enumerate(G.idx):
            Qe[i] = np.einsum("ai,ij,aj->a", cx, K11[e][:L, :L], cx) + np.einsum("ai,ij,aj->a", sx, K22[e][:L, :L], sx) \
                + K22[e][L, L] * pi**2 / 16
            SR[i] = (pi / 2) * (sx @ K22[e][:L, L])
            Qn = np.einsum("ai,ij,aj->a", cn, K11[e][:L, :L], cn) + np.einsum("ai,ij,aj->a", sn, K22[e][:L, :L], sn) \
                + K22[e][L, L] * pi**2 / 16 + (pi / 2) * (sn @ K22[e][:L, L])
            pn = G.mats[e, :-1]
            nus = (2 * m * pn + 2 * Qn) / pn**2
            nu[i] = nus.mean()
            spread[i] = nus.std() / nus.mean()
            mm[i] = m
    return Qe, SR, nu, mm, spread


def rpart(R, L, x):
    """R(u) on the points x: (pi/2) sum_j K22[j, L] sin(ju)/sin(u)."""
    j = R.j
    n2 = sum(len(G.idx) for G in R.groups)
    out = np.empty((n2, len(x)))
    ratio = np.sin(np.outer(x, j)) / np.sin(x)[:, None]
    for G, (K11, K22) in zip(R.groups, kmats(R)):
        for e, i in enumerate(G.idx):
            out[i] = (pi / 2) * (ratio @ K22[e][:L, L])
    return out


def peaks(T, X, Y, cross, sqsq, pi0):
    """Largest singular value of C^{1/2} T S^{1/2} for the extended Gram matrices."""
    n2, Lx, _ = T.shape
    L = Lx - 1
    om = 1 - pi0
    C = np.zeros((n2, Lx, Lx))
    S = np.zeros((n2, Lx, Lx))
    C[:, :L, :L] = X / om[:, None, None]
    S[:, :L, :L] = Y / om[:, None, None]
    S[:, :L, L] = S[:, L, :L] = cross / om[:, None]
    S[:, L, L] = sqsq / om
    lam = np.empty(n2)
    for i in range(n2):
        if pi0[i] > 0:
            C[i, L, L] = 1 / (2 * pi0[i])
            N = np.linalg.cholesky(C[i]).T @ T[i] @ np.linalg.cholesky(S[i])
        else:
            assert T[i, L, 0] == 0
            N = np.linalg.cholesky(C[i, :L, :L]).T @ T[i, :L, :] @ np.linalg.cholesky(S[i])
        lam[i] = np.linalg.svd(N, compute_uv=False)[0]
    return lam


def series(fn, tol, kmin=8):
    """One-sided cosine coefficients c_k (function = c_0 + 2 sum c_k cos 2ku) of the rows of fn,
    each truncated where the tail is below tol times the largest coefficient."""
    K = fn.shape[1]
    c = ft.dct(fn, axis=1) / (2 * K)
    out = []
    for row in c:
        tail = 2 * np.abs(row[::-1]).cumsum()[::-1]
        k = int((tail > tol * np.abs(row).max()).sum())
        out.append(row[: max(k, kmin) + 1].copy())
    return out


def tau(k):
    k = np.asarray(k, dtype=float)
    return -1.0 / (4 * k * k - 1)


def moments(va, ve, n):
    """Means of V cos 2ku, k < n, for V = va + |sin| ve (float)."""
    m = np.arange(-(len(ve) - 1), len(ve))
    two = np.r_[ve[:0:-1], ve]
    k = np.arange(n)
    out = (2 / pi) * (tau(k[:, None] - m[None, :]) @ two)
    out[: min(n, len(va))] += va[: min(n, len(va))]
    return out


def value(c, x):
    return c[0] + 2 * np.cos(2 * np.outer(x, np.arange(1, len(c)))) @ c[1:]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("solution")
    ap.add_argument("prefix")
    ap.add_argument("--K", type=int, default=4096)
    ap.add_argument("--slack", type=float, default=1.0)
    ap.add_argument("--tol", type=float, default=1e-10)
    ap.add_argument("--inflate", type=float, default=1e-8, help="relative inflation of the weights")
    ap.add_argument("--margin", type=float, default=5e-8)
    ap.add_argument("--report-only", action="store_true")
    a = ap.parse_args()
    g, R, L = load(a.solution)
    r, h, f, ts = g["r"], g["h"], g["f"], g["ts"]
    n = len(r) - 1
    j = 2 * np.arange(L) + 1
    T = R.matrices(R.f, R.h)
    d = np.diff(r)
    w = np.stack([d * (2 * r[:-1] + r[1:]) / 6, d * (r[:-1] + 2 * r[1:]) / 6], 1).ravel()
    area = 32 / pi * (w @ f + h[-1, :-1] @ (1 / j[1:]) + (ts[:L] / (2 * j**3)).sum()) + 4 * pi * h[-1, -1]
    print("action", area, "pole c(1)", h[-1, -1], flush=True)
    K = a.K
    x = 0.5 * pi * (np.arange(K) + 0.5) / K
    sx = np.sin(x)
    Qe, SR, nu, mm, spread = qparts(R, L, x)
    Qm = Qe - SR
    print("nu spread max %.2e; mirror minimum relative to the mean %.3e" % (
        spread.max(), (Qm / (Qe + SR).mean(axis=1)[:, None]).min()), flush=True)
    starts = list(g["starts"]) + [2 * n]
    pi0 = np.empty(2 * n)
    for i in range(len(starts) - 1):
        pi0[starts[i]:starts[i + 1]] = g["mt%d" % i][:, -1] / 2
    pi0[T[:, L, 0] == 0] = 0.0
    sl = (a.slack * mm)[:, None]
    disc = sl * sl + 2 * nu[:, None] * Qm
    if disc.min() <= 0:
        raise ArithmeticError("mirror branch not positive")
    rp = np.sqrt(sl * sl + 2 * nu[:, None] * (Qe + SR))
    rm = np.sqrt(disc)
    pp = (sl + rp) / nu[:, None]
    pm = (sl + rm) / nu[:, None]
    RR = rpart(R, L, x)                                   # R(u) = (|sin u| R(u)) / sin u without cancellation
    ep = 2 * RR / (rp + rm)                                  # (pp - pm) / (2 sin u)
    PA = series(0.5 * (pp + pm), a.tol)
    PE = series(ep, a.tol)
    VA = series(0.5 * (1 / pp + 1 / pm), a.tol)
    VE = series(-ep / (pp * pm), a.tol)
    for i in range(2 * n):
        # exact mean of the truncated multiplier: pa_0 + (2/pi) sum_m pe_|m| tau(m)
        m = np.arange(1, len(PE[i]))
        mean = PA[i][0] + (2 / pi) * (PE[i][0] - 2 * (PE[i][1:] / (4.0 * m * m - 1)).sum())
        norm = mean * (1 + a.inflate)
        PA[i] /= norm
        PE[i] /= norm
        VA[i] *= norm
        VE[i] *= norm
    print("degrees: va max %d median %d; ve max %d; pa max %d; pe max %d; total coefficients %d" % (
        max(map(len, VA)) - 1, int(np.median([len(t) for t in VA])) - 1, max(map(len, VE)) - 1,
        max(map(len, PA)) - 1, max(map(len, PE)) - 1, sum(len(t) for q in (VA, VE, PA, PE) for t in q)), flush=True)

    def ints(v):
        return np.rint(B * np.asarray(v)).astype(np.int64)

    polys = [[ints(q[i]) for q in (VA, VE, PA, PE)] for i in range(2 * n)]
    # float replay of the exact tests
    Xp = np.empty((2 * n, L, L)); Yp = np.empty((2 * n, L, L))
    crossp = np.empty((2 * n, L)); sqp = np.empty(2 * n)
    z = np.arange(L)
    worst = -np.inf
    for i, (va, ve, pa, pe) in enumerate(polys):
        va, ve, pa, pe = (t / B for t in (va, ve, pa, pe))
        V = value(va, x) + sx * value(ve, x)
        P = value(pa, x) + sx * value(pe, x)
        gg = V * P
        e = np.abs(gg - 1).max()
        lhs = (P * (2 - gg)).mean()
        worst = max(worst, lhs - (1 - e * e))
        mo = moments(va, ve, 2 * L)
        Xp[i] = mo[abs(z[:, None] - z)] + mo[z[:, None] + z + 1]
        Yp[i] = mo[abs(z[:, None] - z)] - mo[z[:, None] + z + 1]
        k = np.arange(1, len(va))
        ee = np.r_[ve, np.zeros(L + 1)]
        crossp[i] = va[0] / j + 2 * j * (va[1:][None, :] / (j[:, None] ** 2 - 4 * k[None, :] ** 2)).sum(axis=1) \
            + pi / 4 * (ee[:L] - ee[1:L + 1])
        sqp[i] = pi**2 / 8 * mo[0]
    print("rough grid value of mean(p(2-g)) - (1-e^2), largest over the endpoints: %.3e" % worst, flush=True)
    P0 = np.floor(pi0 * B).astype(np.int64)
    lam = peaks(T, Xp, Yp, crossp, sqp, P0 / B)
    order = np.argsort(-lam)[:8]
    print("peaks: max %.9f at endpoint %d; top:" % (lam.max(), lam.argmax()),
          [(int(i), round(float(lam[i]), 8)) for i in order], flush=True)
    fac = 1 / (lam.max() + a.margin)
    print("predicted", area * fac, flush=True)
    if a.report_only:
        return
    rr = np.rint(B * r).astype(np.int64).tolist()
    assert rr[0] == 0 and rr[-1] == B

    def lst(v):
        return np.rint(B * np.asarray(v)).astype(np.int64).tolist()

    cc = lst(h[:, -1] * fac)
    assert cc[0] == 0 and cc[1] == 0
    data = dict(B=B, r=rr, h=lst(h[:, :-1] * fac), c=cc, ts=lst(ts[:L] * fac), f=lst(f * fac),
                poly=[[t.tolist() for t in q] for q in polys], pole=[int(t) for t in P0])
    with gzip.GzipFile(a.prefix + ".json.gz", "wb", mtime=0) as out:
        out.write(json.dumps(data, separators=(",", ":")).encode())
    print("wrote", a.prefix + ".json.gz", flush=True)


if __name__ == "__main__":
    main()
