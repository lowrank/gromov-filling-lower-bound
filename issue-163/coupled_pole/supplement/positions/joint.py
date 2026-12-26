"""Experimental 3,5 position forms using the joint moment constraints in positions.pdf."""
import argparse
import multiprocessing as mp
import time
from math import pi

import numpy as np
import scipy.linalg as sla
import scipy.sparse as sp

from search_pole import Group

J4 = np.zeros((4, 4))
J4[0, 1] = J4[2, 3] = 1.0
J4[1, 0] = J4[3, 2] = -1.0

# Octagon containing the unit disk: (65^2 46^2 >= 60^2 (19^2 + 46^2)).
TEMPLATE = [(13 / 12, 0.0), (23 / 30, 23 / 30), (0.0, 13 / 12), (-23 / 30, 23 / 30), (-13 / 12, 0.0)]


def shared(shape):
    size = int(np.prod(shape))
    return np.frombuffer(mp.RawArray("d", size), dtype=np.float64).reshape(shape)


class Pos:
    def __init__(self, base, template=TEMPLATE, rows=True, cols=True):
        d = np.load(base)
        self.r = r = d["r"].astype(float)
        self.n = n = len(r) - 1
        self.L = L = len(d["j"])
        self.Lx = Lx = L + 1
        self.N = N = 2 * Lx
        self.jm = jm = np.arange(1, 2 * L, 2).astype(float)
        self.ts = ts = d["ts"].astype(float)                      # length L + 1, last entry zero
        self.pinpole = [int(t) for t in d["pin"]]
        self.spec = [(int(s), int(m), float(b)) for s, m, b in zip(d["starts"], d["ms"], d["bends"])]
        starts = [s[0] for s in self.spec] + [2 * n]
        self.groups = [Group(np.arange(starts[i], starts[i + 1]), self.spec[i][1], self.spec[i][2], L, True)
                       for i in range(len(self.spec))]
        self.gof = np.zeros(2 * n, int)
        self.rowof = np.zeros(2 * n, int)
        for gi, G in enumerate(self.groups):
            self.gof[G.idx] = gi
            self.rowof[G.idx] = np.arange(len(G.idx))
        self.mmax = max(G.m for G in self.groups)
        dr = np.diff(r)
        self.dr = dr
        self.w = np.column_stack([dr * (2 * r[:-1] + r[1:]) / 6, dr * (r[:-1] + 2 * r[1:]) / 6]).ravel()
        self.wb = (np.mean(self.w) + self.w) * 0.5
        self.ext = float((ts[:L] / (2 * jm**3)).sum())
        # knot block: h_3.. (L-1), c (1), g_q (L+1: q = 0..L-1 and the square wave), k_q (L)
        self.og = L
        self.ok = 2 * L + 1
        self.og5=3*L+1
        self.ok5=4*L+2
        self.nb = nb = 5 * L + 2
        self.nloc = 2 * nb + 1
        self.lin = np.zeros((n + 1, nb))
        self.lin[n, :L] = np.r_[1 / jm[1:], pi**2 / 8]
        self.lin[n, self.og:self.og + L + 1] = np.r_[1 / jm, pi**2 / 8] / 9
        self.lin[n,self.og5:self.ok5]=np.r_[1/jm,pi**2/8]/25
        self.pin = np.zeros((n + 1, nb), bool)
        for k in self.pinpole:
            self.pin[k, L - 1] = True
        self.pin[:2, L:] = True
        self.pin[:, self.ok] = True                                # the redundant form d(k_1 y_3 P_1)
        self.pin[:,self.ok5]=True
        if not rows:
            self.pin[:, self.og:self.ok] = True
        if not cols:
            self.pin[:, self.ok:] = True
        # antisymmetric units (a, b): B[a, b] += value, B[b, a] -= value
        units = {}

        def unit(a, b):
            return units.setdefault((a, b), len(units))

        P = lambda q: q
        Q = lambda q: Lx + q
        u0 = [unit(P(0), Q(q)) for q in range(L + 1)]                 # T_1q
        u1 = [None] + [unit(P(q), Q(0)) for q in range(1, L + 1)]     # T_q1
        u2 = [unit(P(1), Q(q)) for q in range(L + 1)]                 # T_3q
        u3 = [None] + [unit(Q(0), Q(q)) for q in range(1, L + 1)]     # U_1q
        u4 = [unit(P(q), Q(1)) for q in range(L)]                     # T_q3
        u5 = [None] + [unit(P(0), P(q)) for q in range(1, L)]         # V_1q
        u25=[unit(P(2),Q(q)) for q in range(L+1)]
        u45=[unit(P(q),Q(2)) for q in range(L)]
        self.nraw = nraw = len(units)
        ab = sorted(units, key=units.get)
        self.ua = np.array([t[0] for t in ab])
        self.ub = np.array([t[1] for t in ab])
        self.B0 = np.zeros((N, N))
        for q in range(1, L):
            self.B0[P(q), Q(q)] += ts[q]
            self.B0[Q(q), P(q)] -= ts[q]
        colf = np.r_[jm[1:], 1.0]
        jq = np.r_[jm, 1.0]
        self.template = template
        self.tests = []                                             # per endpoint: list of (X, Y, Coef, Coef^T)
        self.cen = []                                               # the same at the centre of the disk
        for e in range(2 * n):
            i, a = divmod(e, 2)
            re = r[i + a]
            if i >= 1:
                t=r[i]; c0=t**2/9; c5=t**4/25; rad=(1-t*t)/(3*t); rad5=(1-t*t)/(5*t)
                vs=[(c0,0,c5,0)]
                for px,py,qx,qy in template:
                    alpha=(2/(1+t))**0.5
                    p=alpha*(px+1j*py); q=qx+1j*qy
                    z=c0+rad*p
                    u=c5+rad5*(t*t*p+q)
                    vs.append((z.real,z.imag,u.real,u.imag))
            else:
                vs=[(0,0,0,0)]
            lst=[]
            for X,Y,X5,Y5 in vs:
                rws, cls, vls = [], [], []

                def value(u, off, c=1.0):
                    rws.append(u); cls.append(a * nb + off); vls.append(c)

                def slope(u, off, c=1.0):
                    rws.extend((u, u)); cls.extend((off, nb + off)); vls.extend((-c / dr[i], c / dr[i]))

                rws.append(u0[0]); cls.append(2 * nb); vls.append(1.0)          # f
                for q in range(1, L + 1):
                    value(u0[q], q - 1); slope(u0[q], q - 1, re)                 # (r h_q)' and (r c)'
                    value(u1[q], q - 1, colf[q - 1])                            # q h_q and c
                if i >= 1:
                    for q in range(L + 1):
                        off = self.og + q
                        value(u2[q], off)                                       # T_3q += g
                        slope(u0[q], off, X * re)                               # T_1q += g' r X
                        if q == 0:
                            value(u0[0], off, X)                                # T_11 += g X
                        else:
                            value(u1[q], off, jq[q] * X)                        # T_q1 += q g X
                            value(u3[q], off, 3 * Y)                            # U_1q += 3 g Y
                    for q in range(L):
                        off = self.ok + q
                        value(u4[q], off, -1.0)                                 # T_q3 -= k
                        if q == 0:
                            value(u0[0], off, 3 * X)                            # T_11 += 3 k X
                        else:
                            value(u1[q], off, 3 * X)                            # T_q1 += 3 k X
                            slope(u5[q], off, Y * re)                           # V_1q += k' r Y
                            value(u3[q], off, jm[q] * Y)                        # U_1q += q k Y
                    for q in range(L + 1):
                        off = self.og5 + q
                        value(u25[q], off)                                       # T_3q += g
                        slope(u0[q], off, X5 * re)                               # T_1q += g' r X5
                        if q == 0:
                            value(u0[0], off, X5)                                # T_11 += g X5
                        else:
                            value(u1[q], off, jq[q] * X5)                        # T_q1 += q g X5
                            value(u3[q], off, 5 * Y5)                            # U_1q += 3 g Y5
                    for q in range(L):
                        off = self.ok5 + q
                        value(u45[q], off, -1.0)                                 # T_q3 -= k
                        if q == 0:
                            value(u0[0], off, 5 * X5)                            # T_11 += 3 k X5
                        else:
                            value(u1[q], off, 5 * X5)                            # T_q1 += 3 k X5
                            slope(u5[q], off, Y5 * re)                           # V_1q += k' r Y5
                            value(u3[q], off, jm[q] * Y5)                        # U_1q += q k Y5
                Coef = sp.csr_matrix((vls, (rws, cls)), shape=(nraw, self.nloc))
                lst.append((X, Y, Coef, Coef.T.tocsr()))
            self.cen.append(lst[0])
            self.tests.append(lst[1:])
        # state (shared with the workers)
        self.h = shared((n + 1, nb)); self.f = shared((2 * n,)); self.p = shared((2 * n, self.mmax))
        self.h1 = shared((n + 1, nb)); self.f1 = shared((2 * n,)); self.p1 = shared((2 * n, self.mmax))
        self.dh = shared((n + 1, nb)); self.df = shared((2 * n,)); self.dp = shared((2 * n, self.mmax))
        self.Hint = shared((n, 2 * nb, 2 * nb)); self.gint = shared((n, 2 * nb))
        self.elim = shared((2 * n, 2 * nb + 2))
        self.cpred = shared((2 * n,))
        self.h[:, :L] = d["h"]
        self.f[:] = d["f"]
        for gi, G in enumerate(self.groups):
            self.p[G.idx, :G.m] = d["mt%d" % gi]
        if "g" in d.files:
            self.h[:, self.og:self.ok] = d["g"]
            self.h[:,self.ok:self.og5]=d["k"]
        if 'g5' in d:
            self.h[:,self.og5:self.ok5]=d['g5']
            self.h[:,self.ok5:]=d['k5']
        self.keep = {}

    # ----- one endpoint -----
    def local(self, h, f, e):
        i = e // 2
        return np.r_[h[i], h[i + 1], f[e]]

    def factor(self, e, p):
        """Cholesky factor of diag(C, S) for the multipliers p."""
        G = self.groups[self.gof[e]]
        Lx = self.Lx
        out = np.zeros((self.N, self.N))
        out[:Lx, :Lx] = np.linalg.cholesky(G.c.T @ (G.c / p[:, None]))
        out[Lx:, Lx:] = np.linalg.cholesky(G.s.T @ (G.s / p[:, None]))
        return out

    def bmat(self, Coef, loc, b0=1.0):
        raw = Coef @ loc
        B = self.B0 * b0
        np.add.at(B, (self.ua, self.ub), raw)
        np.add.at(B, (self.ub, self.ua), -raw)
        return B

    def columns(self, e, loc, Bc, Lc, b0=1.0):
        """For each test t the real N x 4 matrix W with  L^T (B_t - B_c) L = W J4 W^T."""
        Lx, N = self.Lx, self.N
        out = []
        for X, Y, Coef, CoefT in self.tests[e]:
            D = self.bmat(Coef, loc, b0) - Bc
            W = np.zeros((N, 4))
            W[0, 0] = 1.0
            W[:, 1] = D[0]
            W[Lx, 2] = 1.0
            W[:, 3] = D[Lx]
            W[0, 3] = 0.0
            out.append(Lc.T @ W)
        return out

    @staticmethod
    def balance(W, Hm):
        """Scale the columns in pairs (t, 1/t), which does not change W J4 W^T, so that the diagonal of
        W^T R W is balanced.  Returns the scaled W and the scaled matrix."""
        d = np.ones(4)
        dg = Hm.diagonal().real
        for a in (0, 2):
            if dg[a] > 0 and dg[a + 1] > 0:
                t = (dg[a + 1] / dg[a])**0.25
                d[a] = t
                d[a + 1] = 1 / t
        return W * d, Hm * d[:, None] * d[None, :]

    def phi(self, e, h, f, p, b0=1.0):
        """Barrier of the endpoint, or None."""
        G = self.groups[self.gof[e]]
        p = p[e, :G.m]
        if p.min() <= 0:
            return None
        try:
            Lc = self.factor(e, p)
        except np.linalg.LinAlgError:
            return None
        Lx = self.Lx
        loc = self.local(h, f, e)
        Bc = self.bmat(self.cen[e][2], loc, b0)
        Nm = Lc[:Lx, :Lx].T @ Bc[:Lx, Lx:] @ Lc[Lx:, Lx:]
        try:
            ch = np.linalg.cholesky(np.eye(Lx) - Nm.T @ Nm)
        except np.linalg.LinAlgError:
            return None
        tot = 2 * np.log(ch.diagonal()).sum()
        nt = len(self.tests[e])
        if nt:
            base = tot
            tot = 0.0
            for W in self.columns(e, loc, Bc, Lc, b0):
                W1 = W[:Lx]
                Aa = sla.solve_triangular(ch, Nm.T @ W1, lower=True, check_finite=False)
                Bb = sla.solve_triangular(ch, W[Lx:], lower=True, check_finite=False)
                Hm = (W1.T @ W1 + Aa.T @ Aa + Bb.T @ Bb) + 1j * (Bb.T @ Aa - Aa.T @ Bb)
                W, Hm = self.balance(W, Hm)
                ev = np.linalg.eigvalsh(1j * J4 + Hm)
                if not (ev[1] < 0 < ev[2]):
                    return None
                tot += base + np.log(np.abs(ev)).sum()
            tot /= nt
        return ((2 + G.theta) * np.log(p)).sum() + tot

    def derivs(self, e, mu):
        """Hessian and gradient of the barrier in the local unknowns with the multipliers eliminated."""
        G = self.groups[self.gof[e]]
        m = G.m
        p = self.p[e, :m]
        Lx, N = self.Lx, self.N
        A, Bi = self.ua, self.ub
        loc = self.local(self.h, self.f, e)
        Lc = self.factor(e, p)
        LP = Lc[:Lx, :Lx]; LQ = Lc[Lx:, Lx:]
        I = np.eye(Lx)
        LiP = sla.solve_triangular(LP, I, lower=True, check_finite=False)
        LiQ = sla.solve_triangular(LQ, I, lower=True, check_finite=False)
        Li = np.zeros((N, N)); Li[:Lx, :Lx] = LiP; Li[Lx:, Lx:] = LiQ
        Y1 = G.c / p[:, None]
        Y2 = G.s / p[:, None]
        cX, cY, cC, cCT = self.cen[e]
        Bc = self.bmat(cC, loc)
        Nm = LP.T @ Bc[:Lx, Lx:] @ LQ
        Qi = np.linalg.inv(I - Nm.T @ Nm)
        Qi = (Qi + Qi.T) / 2
        NQ = Nm @ Qi
        RPP = I + NQ @ Nm.T                                         # R_c = [[RPP, -i NQ], [i NQ^T, Qi]]
        RPP = (RPP + RPP.T) / 2
        Rc = np.zeros((N, N), complex)
        Rc[:Lx, :Lx] = RPP; Rc[:Lx, Lx:] = -1j * NQ; Rc[Lx:, :Lx] = 1j * NQ.T; Rc[Lx:, Lx:] = Qi
        # the same in the original coordinates: R = L R_c L^T, G^{-1} R, and K = G^{-1} - G^{-1} R G^{-1}
        Ro = np.zeros((N, N), complex)
        t1 = LP @ RPP; t2 = LP @ NQ; t3 = LQ @ Qi
        Ro[:Lx, :Lx] = t1 @ LP.T; Ro[:Lx, Lx:] = -1j * (t2 @ LQ.T); Ro[Lx:, :Lx] = Ro[:Lx, Lx:].conj().T; Ro[Lx:, Lx:] = t3 @ LQ.T
        GR = np.zeros((N, N), complex)
        u1 = LiP.T @ RPP; u2 = LiP.T @ NQ; u3 = LiQ.T @ NQ.T; u4 = LiQ.T @ Qi
        GR[:Lx, :Lx] = u1 @ LP.T; GR[:Lx, Lx:] = -1j * (u2 @ LQ.T); GR[Lx:, :Lx] = 1j * (u3 @ LP.T); GR[Lx:, Lx:] = u4 @ LQ.T
        KPP = LiP.T @ LiP - u1 @ LiP                                # real
        KQQ = LiQ.T @ LiQ - u4 @ LiQ                                # real
        KPQ = u2 @ LiQ                                              # K_PQ = i KPQ
        KPP = (KPP + KPP.T) / 2; KQQ = (KQQ + KQQ.T) / 2
        Zpp = -(Y1 @ KPP @ Y1.T); Zqq = -(Y2 @ KQQ @ Y2.T); Zpq = -(Y1 @ KPQ @ Y2.T)       # Z_pq = i Zpq
        ii = np.arange(m)
        Zpp[ii, ii] += 1 / p; Zqq[ii, ii] += 1 / p
        YP = Y1 @ GR[:Lx, :]; YQ = Y2 @ GR[Lx:, :]
        tests = self.tests[e]
        nt = len(tests)
        Hs = np.zeros((self.nloc, self.nloc)); gs = np.zeros(self.nloc)
        Fl = np.zeros((m, self.nloc))

        def raw(R, P, Q):
            """Gradient, Hessian and mixed derivative with respect to the antisymmetric units."""
            graw = 2 * R[A, Bi].imag
            Rab = R[np.ix_(A, Bi)]; Rba = R[np.ix_(Bi, A)]
            Hraw = Rab.real * Rba.real + Rab.imag * Rba.imag
            del Rab, Rba
            Raa = R[np.ix_(A, A)]; Rbb = R[np.ix_(Bi, Bi)]
            Hraw -= Raa.real * Rbb.real + Raa.imag * Rbb.imag
            del Raa, Rbb
            Hraw *= 2
            Pa = P[:, A]; Pb = P[:, Bi]
            Fraw = Pa.imag * Pb.real - Pa.real * Pb.imag
            Pa = Q[:, A]; Pb = Q[:, Bi]
            Fraw += Pa.imag * Pb.real - Pa.real * Pb.imag
            Fraw *= 2
            return graw, Hraw, Fraw

        if nt == 0:
            graw, Hraw, Fraw = raw(Ro, YP, YQ)
            gs += cCT @ graw
            Hs += cCT @ (cCT @ Hraw).T
            Fl += (cCT @ Fraw.T).T
            gp = Zpp[ii, ii] + Zqq[ii, ii]
            Hn = Zpp**2 + Zqq**2
            Zpq **= 2
            Hn += Zpq; Hn += Zpq.T
        else:
            UP, UQ, VP, VQ, KUP, KUQ, KVP, KVQ = [], [], [], [], [], [], [], []
            for (X, Y, Coef, CoefT), W in zip(tests, self.columns(e, loc, Bc, Lc)):
                E = Rc @ W
                W, Hm = self.balance(W, W.T @ E)
                E = Rc @ W
                Sinv = 1j * J4 + (Hm + Hm.conj().T) / 2
                St = np.linalg.inv(Sinv)
                St = (St + St.conj().T) / 2
                Ft = Lc @ E                                         # R_t = R - Ft St Ft^*
                Ht = Li.T @ E                                       # K_t = K + Ht St Ht^*
                FP = Y1 @ Ht[:Lx]; FQ = Y2 @ Ht[Lx:]
                FPS = FP @ St; FQS = FQ @ St
                FtH = Ft.conj().T
                graw, Hraw, Fraw = raw(Ro - (Ft @ St) @ FtH, YP - FPS @ FtH, YQ - FQS @ FtH)
                gs += CoefT @ graw
                Hs += CoefT @ (CoefT @ Hraw).T
                Fl += (CoefT @ Fraw.T).T
                del Hraw, Fraw
                UP.append(FPS); UQ.append(FQS); VP.append(FP); VQ.append(FQ)
                kr = lambda U: (U[:, :, None] * U.conj()[:, None, :]).reshape(m, 16)
                KUP.append(kr(FPS)); KUQ.append(kr(FQS)); KVP.append(kr(FP)); KVQ.append(kr(FQ))
            UP = np.hstack(UP); UQ = np.hstack(UQ); VP = np.hstack(VP).conj().T; VQ = np.hstack(VQ).conj().T
            KUP = np.hstack(KUP); KUQ = np.hstack(KUQ); KVP = np.hstack(KVP).conj().T; KVQ = np.hstack(KVQ).conj().T
            # sum over the tests of |Z - A_t|^2 (entrywise) with A_t of rank four
            App = UP @ VP; Aqq = UQ @ VQ; Apq = UP @ VQ
            gp = nt * (Zpp[ii, ii] + Zqq[ii, ii]) - (App[ii, ii] + Aqq[ii, ii]).real
            Hn = nt * (Zpp**2 + Zqq**2) - 2 * (Zpp * App.real + Zqq * Aqq.real)
            del App, Aqq
            Hn += (KUP @ KVP).real + (KUQ @ KVQ).real
            T = nt * Zpq**2 - 2 * Zpq * Apq.imag + (KUP @ KVQ).real      # |i Zpq - Apq|^2 summed
            del Apq
            Hn += T; Hn += T.T
            del T
            gs /= nt; Hs /= nt; gp /= nt; Hn /= nt; Fl /= nt
        del Zpp, Zqq, Zpq
        gp += G.theta / p
        Hn[ii, ii] += G.theta / p**2
        Hn = (Hn + Hn.T) / 2
        if mu is None:                                             # raw pieces (for tests of the derivatives)
            return gs, Hs, gp, Hn, Fl
        Wn = np.linalg.inv(Hn)
        u = Wn @ G.wt
        Wn -= np.outer(u, u) / (u @ G.wt)
        Wg = Wn @ gp
        WF = Wn @ Fl
        gs += Fl.T @ Wg
        Hs += Fl.T @ WF
        self.keep[e] = (Wg, WF)
        self.cpred[e] = self.wb[e] * float(gp @ Wg)
        return Hs * self.wb[e], gs * self.wb[e]

    def reduce(self, i, mu, tau=0.0):
        """Both endpoints of interval i: eliminate f and store the reduced blocks."""
        nb = self.nb
        Hk = np.zeros((2 * nb, 2 * nb)); gk = np.zeros(2 * nb)
        for e in (2 * i, 2 * i + 1):
            Hs, gs = self.derivs(e, mu)
            H = -Hs
            g = gs
            g[-1] += self.w[e] / mu
            aa = H[-1, -1]; row = H[-1, :-1].copy()
            Hk += H[:-1, :-1] - np.outer(row, row) / aa
            gk += g[:-1] - row * g[-1] / aa
            self.elim[e, 0] = aa; self.elim[e, 1] = g[-1]; self.elim[e, 2:] = row
        self.Hint[i] = Hk
        self.gint[i] = gk

    def newp(self, e):
        G = self.groups[self.gof[e]]
        i = e // 2
        Wg, WF = self.keep[e]
        self.dp[e, :G.m] = Wg + WF @ np.r_[self.dh[i], self.dh[i + 1], self.df[e]]

    def center(self, e, iters=60, tol=1e-12):
        """Newton iteration in the multipliers of one endpoint at fixed radial data."""
        G = self.groups[self.gof[e]]
        m = G.m
        val = self.phi(e, self.h, self.f, self.p)
        gain = 0.0
        for it in range(iters):
            self.derivs(e, 1.0)
            dp, WF = self.keep.pop(e)
            del WF
            gain = 0.5 * self.cpred[e] / self.wb[e]
            if not np.isfinite(gain) or gain < tol:
                break
            lam = 1.0
            ok = False
            p0 = self.p[e, :m].copy()
            for _ in range(40):
                self.p1[e, :m] = p0 + lam * dp
                v = self.phi(e, self.h, self.f, self.p1)
                if v is not None and (gain < 1e-7 or v >= val + 0.1 * lam * gain - 1e-12 * abs(val)):
                    ok = True
                    break
                lam *= 0.5
            if not ok:
                break
            self.p[e, :m] = self.p1[e, :m]
            val = v
        return gain


S = None


def work(conn, intervals):
    while True:
        msg = conn.recv()
        try:
            if msg[0] == "step":
                for i in intervals:
                    S.reduce(i, msg[1])
                conn.send(True)
            elif msg[0] == "dp":
                for i in intervals:
                    S.newp(2 * i); S.newp(2 * i + 1)
                conn.send(True)
            elif msg[0] == "value":
                h, f, p = (S.h1, S.f1, S.p1) if msg[1] else (S.h, S.f, S.p)
                tot = 0.0
                for i in intervals:
                    for e in (2 * i, 2 * i + 1):
                        v = S.phi(e, h, f, p, msg[2])
                        if v is None:
                            tot = None
                            break
                        tot += S.wb[e] * v
                    if tot is None:
                        break
                conn.send(tot)
            elif msg[0] == "center":
                conn.send(max(max(S.center(2 * i), S.center(2 * i + 1)) for i in intervals))
            else:
                return
        except Exception as err:                                   # report and keep the worker alive
            conn.send(("error", repr(err)))


class Farm:
    def __init__(self, jobs):
        n = S.n
        order = np.argsort([-(S.groups[S.gof[2 * i]].m) for i in range(n)], kind="stable")
        self.conns = []
        self.procs = []
        for w in range(jobs):
            a, b = mp.Pipe()
            pr = mp.Process(target=work, args=(b, [int(t) for t in order[w::jobs]]), daemon=True)
            pr.start()
            self.conns.append(a); self.procs.append(pr)

    def call(self, *msg):
        for c in self.conns:
            c.send(msg)
        out = [c.recv() for c in self.conns]
        for o in out:
            if isinstance(o, tuple) and o and o[0] == "error":
                raise RuntimeError(o[1])
        return out

    def close(self):
        for c in self.conns:
            c.send(("quit",))


def objective(h, f):
    return float(f @ S.w + (h * S.lin).sum() + S.ext)


def value(farm, trial, b0=1.0):
    out = farm.call("value", trial, b0)
    if any(o is None for o in out):
        return None
    return float(sum(out))


def direction(mu, tau=0.0):
    """Solve the block tridiagonal Newton system assembled by the workers."""
    n, nb = S.n, S.nb
    D = np.zeros((n + 1, nb, nb)); E = np.zeros((n, nb, nb)); rhs = S.lin / mu
    for i in range(n):
        Hk = S.Hint[i]
        D[i] += Hk[:nb, :nb]; D[i + 1] += Hk[nb:, nb:]; E[i] = Hk[:nb, nb:]
        rhs[i] += S.gint[i, :nb]; rhs[i + 1] += S.gint[i, nb:]
    if tau:
        for kn in range(n + 1):
            D[kn][np.arange(nb), np.arange(nb)] *= 1 + tau
    for kn in range(n + 1):
        pn = S.pin[kn]
        D[kn][pn, :] = 0; D[kn][:, pn] = 0; D[kn][pn, pn] = 1; rhs[kn][pn] = 0
        if kn < n:
            E[kn][pn, :] = 0
        if kn > 0:
            E[kn - 1][:, pn] = 0
    rhs0 = rhs.copy()
    dh = np.zeros_like(rhs)
    Ms = []
    for i in range(n):
        Mi = np.linalg.solve(D[i], np.column_stack([E[i], rhs[i]]))
        D[i + 1] -= E[i].T @ Mi[:, :nb]; rhs[i + 1] -= E[i].T @ Mi[:, nb]
        Ms.append(Mi)
    dh[n] = np.linalg.solve(D[n], rhs[n])
    for i in range(n - 1, -1, -1):
        dh[i] = Ms[i][:, nb] - Ms[i][:, :nb] @ dh[i + 1]
    df = np.zeros(2 * n)
    for e in range(2 * n):
        i = e // 2
        df[e] = (S.elim[e, 1] - S.elim[e, 2:] @ np.r_[dh[i], dh[i + 1]]) / S.elim[e, 0]
    return dh, df, float((rhs0 * dh).sum())          # the last number is the Newton decrement of the reduced system


def save(name):
    L = S.L
    d = dict(h=S.h[:, :L].copy(), f=S.f.copy(), r=S.r, j=S.jm, ts=S.ts, g=S.h[:, S.og:S.ok].copy(), k=S.h[:,S.ok:S.og5].copy(),g5=S.h[:,S.og5:S.ok5].copy(),k5=S.h[:,S.ok5:].copy(),
             starts=np.array([G.idx[0] for G in S.groups]), ms=np.array([G.m0 for G in S.groups]),
             bends=np.array([G.bend for G in S.groups]), pin=np.array(S.pinpole), smooth=np.array(1),
             template=np.array(S.template))
    for i, G in enumerate(S.groups):
        d["mt%d" % i] = S.p[G.idx, :G.m].copy()
        d["wt%d" % i] = G.wt
        d["u%d" % i] = G.u
    np.savez(name + ".npz", **d)


def optimize(farm, name, mu0, mu1, shrink=0.5, inner=60, trust=0.5, tol=1e-4, log=print, first=400, verbose=False, adaptive=False):
    """Path following.  At each barrier value: damped Newton steps (Armijo test, and the new node matrices
    must dominate the fraction 1 - trust of the old ones) until the predicted gain, or two consecutive
    gains, are below tol (in units of objective / mu).  When the reduced system is not positive definite
    numerically, its diagonal is increased."""
    t0 = time.time()
    mu = mu0
    v = value(farm, False)
    assert v is not None, "the start is not feasible"
    fac = 32 / pi
    total = 0
    if adaptive:
        trust = 0.125
    best = objective(S.h, S.f)
    stepguess = 0.25
    while True:
        lam = 1.0
        small = 0
        state = "max"
        for it in range(first if mu == mu0 else inner):
            farm.call("step", mu)
            total += 1
            tau = 0.0
            ok = False
            while True:
                dh, df, dec = direction(mu, tau)
                pred = 0.5 * (dec + float(S.cpred.sum()))
                if 0 <= dec and pred < tol:
                    state = "ok"
                    break
                if dec > 0:
                    S.dh[:] = dh; S.df[:] = df
                    farm.call("dp")
                    dobj = (float((S.lin * dh).sum()) + float(S.w @ df)) / mu
                    lam = stepguess if adaptive else 1.0
                    for _ in range(12):
                        S.h1[:] = S.h + lam * dh; S.f1[:] = S.f + lam * df; S.p1[:] = S.p + lam * S.dp
                        v1 = value(farm, True)
                        if v1 is not None and lam * dobj + (v1 - v) >= 1e-3 * lam * dec:
                            S.h1[:] -= trust * S.h; S.f1[:] -= trust * S.f; S.p1[:] -= trust * S.p
                            if value(farm, True, 1 - trust) is not None:
                                ok = True
                                break
                        lam *= 0.5
                if ok or tau >= 1e-3:
                    break
                tau = max(tau * 100, 1e-9)
            if not ok:
                if state != "ok":
                    state = "stalled"
                break
            gain = lam * dobj + (v1 - v)
            if verbose:
                log("   it %d dec %.3e pred %.3e tau %.0e lam %.3g gain %.3e |dh| %.2e |dg| %.2e |dk| %.2e |df| %.2e t %.0f" % (
                    it, dec, pred, tau, lam, gain, np.abs(dh[:, :S.og]).max(), np.abs(dh[:, S.og:S.ok]).max(),
                    np.abs(dh[:, S.ok:]).max(), np.abs(df).max(), time.time() - t0))
            S.h[:] += lam * dh; S.f[:] += lam * df; S.p[:] += lam * S.dp
            v = v1
            if adaptive:
                stepguess = min(1., 2*lam)
                score = objective(S.h, S.f)
                if score > best:
                    best = score
                    save(name + "_best")
            small = small + 1 if gain < tol else 0
            if small >= 2:
                state = "flat"
                break
        log("mu %.2e it %d (%d) %s lam %.2g pred %.1e obj %.9f  c(1) %.5f |g| %.3f |k| %.3f t %.0f" % (
            mu, it + 1, total, state, lam, pred, objective(S.h, S.f) * fac + 0.0, S.h[-1, S.L - 1],
            np.abs(S.h[:, S.og:S.ok]).max(), np.abs(S.h[:, S.ok:]).max(), time.time() - t0))
        save(name)
        if mu <= mu1 * 1.0001:
            break
        mu = max(mu * shrink, mu1)


def main():
    mp.set_start_method("fork",force=True)
    global S
    ap = argparse.ArgumentParser()
    ap.add_argument("base"); ap.add_argument("out")
    ap.add_argument("--mu0", type=float, default=3e-5); ap.add_argument("--mu1", type=float, default=1e-7)
    ap.add_argument("--shrink", type=float, default=0.5); ap.add_argument("--inner", type=int, default=60)
    ap.add_argument("--jobs", type=int, default=4); ap.add_argument("--first", type=int, default=400)
    ap.add_argument("-v", "--verbose", action="store_true"); ap.add_argument("--tol", type=float, default=1e-4)
    ap.add_argument("--free-k1", action="store_true", help="keep the redundant form d(k_1 y_3 P_1)")
    ap.add_argument("--no-rows", action="store_true"); ap.add_argument("--no-cols", action="store_true")
    ap.add_argument("--scale", type=float, default=1.0, help="factor applied to the radial data first")
    ap.add_argument("--center", action="store_true", help="only re-center the multipliers at fixed radial data")
    ap.add_argument("--fresh", action="store_true", help="start from zero radial data and uniform multipliers")
    ap.add_argument("--blend", type=float, default=1.0, help="start from BLEND * (given point) + (1 - BLEND) * (trivial point)")
    ap.add_argument("--plain", action="store_true", help="multiplier barrier 2 sum log p (no node weights)")
    ap.add_argument("--flat", action="store_true", help="equal barrier weights for all endpoints")
    ap.add_argument("--gon", type=int, default=0, help="test with a regular K-gon (floating point template) with two coupled moments")
    ap.add_argument("--adaptive", action="store_true", help="adapt the initial step and save the best iterate")
    a = ap.parse_args()
    K = a.gon or 12
    aa=np.sin(np.pi*np.arange(1,K-1)/(K-1))
    beta1=aa@aa/(aa[1:]@aa[:-1])
    beta2=aa@aa/(aa[2:]@aa[:-2])
    ang=2*np.pi*np.arange(K//2+1)/K
    template=list(zip(beta1*np.cos(ang),beta1*np.sin(ang),-beta2*np.cos(2*ang),-beta2*np.sin(2*ang)))
    S = Pos(a.base, template=template, rows=not a.no_rows, cols=not a.no_cols)
    if a.free_k1:
        S.pin[2:, S.ok] = False
    if a.plain:
        for G in S.groups:
            G.theta[:] = 0.0
    if a.flat:
        S.wb[:] = np.mean(S.w)
    if a.fresh:
        S.h[:] = 0.0; S.f[:] = 0.0
        for G in S.groups:
            S.p[G.idx, :G.m] = G.p0
    if a.blend < 1.0:                                              # towards the trivial interior point
        S.h *= a.blend; S.f *= a.blend
        for G in S.groups:
            S.p[G.idx, :G.m] = a.blend * S.p[G.idx, :G.m] + (1 - a.blend) * G.p0
    if a.scale != 1.0:
        S.h *= a.scale; S.f *= a.scale; S.ts = S.ts * a.scale; S.B0 *= a.scale
        S.ext *= a.scale
    farm = Farm(a.jobs)
    log = lambda *x: print(*x, flush=True)
    log("n %d L %d tests %d unknowns per knot %d start %.9f" % (S.n, S.L, sum(map(len, S.tests)), S.nb, objective(S.h, S.f) * 32 / pi))
    if a.center:
        out = farm.call("center")
        log("re-centered: largest remaining gain %.2e" % max(out))
        save(a.out)
    else:
        optimize(farm, a.out, a.mu0, a.mu1, a.shrink, a.inner, log=log, first=a.first, verbose=a.verbose, tol=a.tol, adaptive=a.adaptive)
    farm.close()


if __name__ == "__main__":
    main()
