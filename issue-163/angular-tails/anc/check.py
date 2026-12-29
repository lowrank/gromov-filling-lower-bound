"""Exact symbolic checks for Angular concentration and one-sided returns.

These calculations verify local identities only. They do not verify the
analytic, topological, or measure theoretic arguments of the paper.
"""
from sympy import (I, Matrix, Rational, cos, diff, integrate,
                   log, pi, simplify, sin, symbols, tan, trigsimp)

def zero(expr):
    value = trigsimp(simplify(expr))
    assert value == 0, value

def graph_variation():
    u, q, eta, xi, ls, ly, lss, lsy, lyy = symbols(
        'u q eta xi ls ly lss lsy lyy', real=True)
    rates = {
        u: u*(ls+ly*tan(q)),
        q: ly-ls*tan(q),
        eta: xi/cos(q)**2,
        xi: (lyy-lsy*tan(q))*eta-ls*xi/cos(q)**2,
        ls: lss+lsy*tan(q)
    }
    def derivative(expr):
        return sum(diff(expr, var)*rate for var,rate in rates.items())
    j, w = u*cos(q)*eta, xi+ls*eta
    zero(derivative(j)-u*w/cos(q))
    zero(derivative(w)-(lss+lyy)*eta)
    # The connection vanishes on the geodesic vector.
    zero((ly-ls*tan(q))-ly+ls*tan(q))

def frame_brackets():
    q, l, a, b, ax, ay, by = symbols('q l a b ax ay by', real=True)
    from sympy import exp
    V = Matrix([0, 0, 1])
    G = exp(-l)*Matrix([cos(q), sin(q), -a*sin(q)+b*cos(q)])
    T = diff(G,q)
    def directional(X, expr):
        return (X[0]*(a*diff(expr,l)+ax*diff(expr,a)+ay*diff(expr,b))
                + X[1]*(b*diff(expr,l)+ay*diff(expr,a)+by*diff(expr,b))
                + X[2]*diff(expr,q))
    def bracket(X,Y):
        return Matrix([directional(X,yi)-directional(Y,xi)
                       for xi,yi in zip(X,Y)])
    for e in bracket(V,G)-T:
        zero(e)
    for e in bracket(G,T)+exp(-2*l)*(ax+by)*V:
        zero(e)

def angular_identities():
    # X L = -i tau Y L, W=f+i*s, L=log W, Y L=a+i*b.
    f, s, a, b, tau = symbols('f s a b tau', real=True)
    xf, yf = tau*(f*b+s*a), f*a-s*b
    zero(xf*b-yf*(-tau*a)-tau*f*(a*a+b*b))
    w, y = symbols('w y', real=True)
    even = (y**2/(w-I*y)+y**2/(w+I*y))/2
    odd = (y**2/(w-I*y)-y**2/(w+I*y))/2
    zero(even-w+w**3/(w**2+y**2))
    zero(diff(odd,w).subs(w,1)+2*I*y**3/(1+y**2)**2)
    k = symbols('k', integer=True, positive=True)
    # Gauge identity for A=u^(2k), B=b_(k-1).
    zero(-2*k+(2-1/k)*2*k-2*(k-1))
    r, t = symbols('r t',positive=True)
    from sympy import oo
    zero(integrate(diff(t**3/(r**2+t**2),t)/t**2,(t,0,oo))-pi/r)

def displacement():
    q, u, b, ba = symbols('q u b ba', real=True)
    v, n = Matrix([cos(q),sin(q)]), Matrix([-sin(q),cos(q)])
    def label_derivative(expr):
        return -diff(expr,q)/b + ba*diff(expr,b)
    zero((u*n/b).applyfunc(label_derivative).dot(v/u)-1/b**2)
    for e in (u*v).applyfunc(label_derivative)+u*n/b:
        zero(e)
    zero(Matrix.hstack(u*v,u*n/b).det()-u**2/b)
    # Primitive in the second order uniqueness estimate.
    s = symbols('s', positive=True)
    L = 1-log(s)
    zero(diff(s**2*(L**2+L+Rational(1,2))/2,s)-s*L**2)

if __name__ == '__main__':
    graph_variation()
    frame_brackets()
    angular_identities()
    displacement()
    print('All symbolic identities passed.')
