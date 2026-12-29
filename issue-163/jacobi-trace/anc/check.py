"""Check the threshold bracket and local identities of the manuscript."""
from fractions import Fraction as Q
from math import factorial
import sympy as S


def atan_partial(q, n):
    return sum((-1) ** j * q ** (2 * j + 1) / (2 * j + 1)
               for j in range(n + 1))


def trig_partial(x, shift, n):
    return sum((-1) ** j * x ** (2 * j + shift) / factorial(2 * j + shift)
               for j in range(n + 1))


def thresholds():
    # Alternating partial sums in Machin's formula.
    lo = Q('3.14159265358979323846')
    hi = lo + Q(1, 10 ** 20)
    assert lo < 16 * atan_partial(Q(1, 5), 15) - 4 * atan_partial(Q(1, 239), 4)
    assert hi > 16 * atan_partial(Q(1, 5), 16) - 4 * atan_partial(Q(1, 239), 5)
    # The sign of Phi(a)+1 is the sign of the following difference.
    a, b = Q('1.67480360798'), Q('1.674803608')
    x, y = lo * (2 - a) / 2, hi * (2 - b) / 2
    assert 0 < y < x < 1
    small = lo * (a*a + 1) * trig_partial(x, 1, 7) - 4*a * trig_partial(x, 0, 6)
    large = hi * (b*b + 1) * trig_partial(y, 1, 6) - 4*b * trig_partial(y, 0, 7)
    assert small > Q(1, 10**11) and large < 0
    assert Q('2.804967125') < a*a < b*b < Q('2.804967126')
    print('Proved by rational bounds: 2.804967125 < b_3^2 < 2.804967126')


def vanish(expression):
    if isinstance(expression, S.MatrixBase):
        for z in expression:
            vanish(z)
        return
    assert S.trigsimp(S.simplify(S.expand_trig(expression))) == 0, expression


def green():
    t, b = S.symbols('t b', real=True)
    h = S.pi / 2
    G = -S.sin(b*(t-h))/(2*b*S.cos(b*h))
    V = G.diff(t)
    vanish(G.diff(t, 2) + b*b*G)
    vanish(G.subs(t, 0) + G.subs(t, 2*h))
    vanish(V.subs(t, 0) + V.subs(t, 2*h) + 1)
    vanish(G.subs(t, 0) - S.tan(b*h)/(2*b))
    vanish(G.subs(b, 2) + S.sin(2*t)/4)
    Phi = b*b + 4*b/S.pi*S.cot(b*h)
    vanish(Phi.diff(b) - (4/S.pi*S.cot(b*h) - 2*b*S.cot(b*h)**2))
    # Hilbert-Schmidt identity for the critical kernel.
    vanish(S.sin(2*t)**2 / 16 - (1 - S.cos(4*t)) / 32)
    assert 32 * (1 + 1 + 2**2) == 192


def kicks():
    L, b, a, A = S.symbols('L b a A', positive=True)
    N = lambda z: S.Matrix([[1, 0], [z, 1]])
    free = lambda t: S.Matrix([[1, t], [0, 1]])
    c, s = S.cos(b*L), S.sin(b*L)
    T = N(a) * S.Matrix([[c, s/b], [-b*s, c]])
    vanish(T.det() - 1)
    vanish(T.trace() - (2*c + a*s/b))
    vanish(T.subs(a, -2*b*c/s)**2 + S.eye(2))
    three = T.subs({L: S.pi/3, b: 2, a: 8/S.sqrt(3)})
    vanish(three.trace() - 1)
    vanish(three**3 + S.eye(2))
    vanish((3*8/S.sqrt(3))**2 - 192)
    vanish(1 + S.cos(4*S.pi/3) + S.cos(8*S.pi/3))
    vanish(S.sin(4*S.pi/3) + S.sin(8*S.pi/3))
    T = N(A) * free(L/2) * N(-a) * free(L/2)
    vanish(T.det() - 1)
    vanish(T.trace() - (2 + L*(A-a) - A*a*L**2/4))
    critical = (2 + L*A)/(L + A*L**2/4)
    vanish(T.subs(a, critical)**2 + S.eye(2))
    vanish(4/L - critical - 8/(L*(4 + A*L)))
    vanish(S.limit(2*critical.subs(L, S.pi/2), A, S.oo) - 16/S.pi)


def graphs():
    # Graph variation of (y,theta) by (eta,xi) at fixed first coordinate.
    u, th, ls, lss, lsy, lyy, eta, xi = S.symbols('u th ls lss lsy lyy eta xi')
    c = S.cos(th)
    etap = xi/c**2
    xip = (lyy-lsy*S.tan(th))*eta - ls*etap
    vanish(u*ls/c*eta + u*c*etap - u/c*(xi + ls*eta))
    vanish(xip + (lss + lsy*S.tan(th))*eta + ls*etap - (lss+lyy)*eta)
    y, m = S.symbols('y m', positive=True)
    h = S.log(S.E/y)
    f = y**2*h**m/2
    # Check on the positive side in the collar, using h'= -1/y.
    H = S.Symbol('H', positive=True)
    second = f.diff(y, 2).subs(h, H)
    vanish(second - (H**m - 3*m*H**(m-1)/2 + m*(m-1)*H**(m-2)/2))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    thresholds()
    green()
    kicks()
    graphs()
    print('All symbolic identities passed.')
