# Symbolic checks for the companion paper.
"""Exact checks for Lines, integer multiplicity and the second variation of circle filling area.

Run python3 -B check_lines.py with SymPy. No data files or network are used.
The script checks algebraic identities. It does not verify the analytic arguments.
"""
import sympy as sp

if not __debug__:
    raise RuntimeError("Use Python without -O so that checks are enabled.")


def zero(expr):
    residual = sp.factor(sp.cancel(expr))
    assert residual == 0, residual


def cof(matrix):
    return matrix.adjugate().T


def transport():
    b00, b01, b10, b11, r, s = sp.symbols("b00 b01 b10 b11 r s")
    B = sp.Matrix([[b00, b01], [b10, b11]])
    S = sp.Matrix([[r, s], [s, -r]])
    C = (sp.eye(2) - S) * B
    n = sp.Matrix(sp.symbols("x y"))
    g = sp.Matrix(sp.symbols("g1 g2"))
    U = g - B.T * S * n
    den = 1 - r**2 - s**2
    zero(C.det() - B.det() * den)
    for entry in den * cof(B) - (sp.eye(2) - S) * cof(C):
        zero(entry)
    v = C.T * n + g
    slack = 1 - v.dot(v)
    low = (1 - (C.T*n).dot(C.T*n)) / 2 - den * B.det() * n.dot(S*n)
    remainder = -(slack + g.dot(g))/2 + n.dot((cof(C)-C-S*cof(C))*g)
    zero(den * n.dot(cof(B)*U) - low - remainder)
    a, b, c, d, e = sp.symbols("a b c d e")
    D = sp.Matrix([[a, b], [c, -a]])
    L = D + sp.Matrix([[d, e], [e, -d]])
    sym = (D + D.T)/2
    zero(-(D.T*D).trace()/2 + (sym.T*sym).trace() - ((L-D).T*(L-D)).trace()/2
         - L.det() - (D*L).trace())
    h, w, t, hp = sp.symbols("h w t hp")
    # h=zeta, w=r_a, t=tan f.  Xh=hp, Xw=w t and Xt=1+t^2.
    X = lambda f: sp.diff(f,h)*hp + sp.diff(f,w)*w*t + sp.diff(f,t)*(1+t**2)
    K = w+t*h
    zero(K**2 + 2*K*hp + h**2 - X((w**2/(1+t**2)+h**2)*t+2*w*h))
    print("Cofactor split, second-variation algebra and geodesic derivative verified.")


def disk_test():
    u = sp.symbols("u", nonnegative=True)
    a = (1 + sp.sqrt(1+4*u))/2
    zero(sp.diff(a*a, u, 2) + 2/(1+4*u)**sp.Rational(3,2))
    phi = u**2*(1-u)**2
    zero(sp.diff(phi, u, 2) - (2-12*u*(1-u)))
    zero(sp.integrate(phi, (u,0,1)) - sp.Rational(1,30))
    kernel = 1 + 4*u + 3*(2*u-1)**2 + 6*u**2
    zero(14-kernel - (1-u)*(10+18*u))
    assert 14*(1+sp.Rational(5,3)) + sp.Rational(5,3) == 39
    assert 16000**2 > (2*39*75)**2 * 5
    print("Polynomial modulus separation, including 1/16000, verified.")


def waves():
    t, m, v = sp.symbols("t m v", positive=True)
    # v stands for t^m. Differentiate it by the chain rule.
    rho, z = 2*sp.sqrt(t)/(1+t), (1-t)/(1+t)
    omega = (1+t)/(t*(1-t))
    h0 = v
    h1 = m*(1-t*t)*v/t
    h2 = (m*(m-1)*(1-t*t)**2/(2*t*t) - m*(1-t*t))*v
    y = 1-t*t

    def dt(expr):
        return sp.diff(expr,t) + m*v/t*sp.diff(expr,v)

    def integral(polynomial, power):
        # Integral of t^power times a polynomial from 0 to 1.
        terms = sp.Poly(sp.cancel(polynomial), t).terms()
        return sp.factor(sum(c/(power+j+1) for (j,),c in terms))

    for even in (False, True):
        # Divide the even wave by i so a, b and d are all real.
        if even:
            k = 2*m
            a, b, d = rho*(h0-h1)/2, -rho*h0/2, rho*(h1-h2)/2
            q = 3+z*z
            extra = -rho*(a*h1 + (a-b)*h0)/z
            density = sp.Rational(9,4)*m**2*((m+1)*t-(m-1))**2
            power = 2*m-2
            weight = 9*m*(5*m**2-1)/(4*(4*m**2-1))
        else:
            k = 2*m+1
            a, b, d = (h0+t*h1)/(1+t), t*h0/(1+t), (h1+t*h2)/(1+t)
            q = rho**2
            extra = 0
            density = sp.Rational(9,4)*m**2*(m+1)**2*(1-t)**2
            power = 2*m-1
            weight = 9*m*(m+1)/(8*(2*m+1))
        gain = sp.Rational(9,8)*(rho/z)**2*d**2
        zero(gain * 2/(1+t)**2 - density*v**2 / t**(2*m-power))
        zero(integral(density, power)-weight)
        flux = sp.factor(z*(a**2+b**2) - k*(a**2-b**2)
                         + rho**2/(8*z)*(q-(a+b)**2+5*(a-b)**2+4*a*d) + extra)
        # Independent differential check. The real entries of L in the
        # meridian frame are [[l00, i*l01], [i*l10, l11]].
        l00 = rho*(1+t)**2/2*dt(a+b)
        l01 = rho*(1+t)**2/2*dt(a-b)
        l10 = (k*(a+b)-z*(a-b))/rho
        l11 = (-k*(a-b)+z*(a+b))/rho
        zero(l00+l11)
        ss = 3*rho*d/(4*z)
        D00, D01, D10 = l00-ss, l01-ss, l10-ss
        # K = (c_a/E + rho*cos(psi)*zeta)/z.
        c2 = (1-rho**2+3*rho**4/8 if even else rho**2*(1+3*z**2)/8)
        K2 = (c2+rho**2/8*(-(a+b)**2+5*(a-b)**2+4*a*d)+z*extra)/z**2
        cost = K2 + D00**2 + D01*D10
        zero(dt(flux) - 2*(cost-gain)/(1+t)**2)
        base = flux.subs({m:1, v:t})
        delta = sp.factor(flux.subs({m:m+1, v:v*t}, simultaneous=True)-flux)
        if even:
            zero(base - 3*t*y)
            zero(delta - v**2*(1-t)/t*(m*(1+t)+t)*
                 (m**2*(1-t)**2 - 2*m*(1-t)*(2*t+1) + 3*t*(1+t)))
            zero(integral(base*omega,0)-7)
            L = 7*m-sp.Rational(1,2)+3*m/(2*(4*m**2-1))
            zero(integral(delta*omega*t**2/v**2, 2*m-2) - L.subs(m,m+1)+L)
            zero((1-t)*(1+t)**3*flux*t/(m*y*v**2)
                 - (2*(1+t+t*t)*t*t/(m*y)*(1/v**2-1)
                    -t*(t*t+4*t+1)+m*y*(t+2)*(2*t+1)-m*m*y*y))
            minimum = flux.subs({m:4, v:t**4}).subs(t,sp.Rational(1,4))
            zero(minimum - sp.Rational(7335,16384))
            assert 12*minimum > 5
        else:
            zero(base + 2*t**2*(1-t)**2)
            zero(delta - (m+1)**2*v**2*(1-t)**2*(m-(m+2)*t**2))
            zero(delta*omega - dt((m+1)**2*v**2*y**2/2))
            zero(base*omega - sp.diff((y**2-1)/2,t))
            minimum = flux.subs({m:2, v:t**2}).subs(t,sp.Rational(1,4))
            zero(12*minimum-sp.Rational(1,2)-sp.Rational(7,256))
            zero(12*base.subs(t,sp.Rational(1,4))-sp.Rational(1,2)+sp.Rational(43,32))
        print(("Even" if even else "Odd") +
              " weights, derivative of cumulative flux, recurrence and scale integral verified.")


if __name__ == "__main__":
    transport()
    disk_test()
    waves()
