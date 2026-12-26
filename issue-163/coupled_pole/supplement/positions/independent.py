"""Recompute each floating point endpoint in moving coordinates by direct exterior products. No imports from optimizer."""
import numpy as np
from scipy.linalg import cholesky
from math import pi
import sys

def audit(path):
    a=dict(np.load(path)); r=a['r']; j=a['j']; n=len(r)-1; L=len(j)
    m=L+1; N=2*m
    I=np.eye(N)
    P,Q=I[:m],I[m:]
    d=np.diff(r)
    f=a['f']
    action=((d*(2*r[:-1]+r[1:]))@f[::2]+(d*(r[:-1]+2*r[1:]))@f[1::2])/6
    action+=np.sum(a['ts'][:L]/(2*j**3))+a['h'][-1]@np.r_[1/j[1:],pi*pi/8]
    for mode,s in [(3,''),(5,'5')]:
        if 'g'+s in a:action+=a['g'+s][-1]@np.r_[1/j,pi*pi/8]/mode**2
    if 'g5' in a:
        K=(len(a['template'])-1)*2
        assert K>=6 and K%2==0
        aa=np.sin(pi*np.arange(1,K-1)/(K-1))
        b1=(aa@aa)/(aa[1:]@aa[:-1]);b2=(aa@aa)/(aa[2:]@aa[:-2])
        z=np.exp(2j*np.arange(K)*pi/K)
    elif 'g' in a:
        p,q=a['template'].T
        z=np.r_[p+1j*q,p-1j*q]
    else:z=np.array([0.])
    def wedge(x,y):return np.outer(x,y)-np.outer(y,x)
    least=1;largest=0;ww=0;largest_angle=0.;smallest_p=1
    for e in range(2*n):
        i,side=divmod(e,2);a0=r[i];x=r[i+side]
        group=np.searchsorted(a['starts'],e,side='right')-1
        m0=a['ms'][group]
        t,wq=np.polynomial.legendre.leggauss(m0)
        assert a['bends'][group]<0
        t=(1+t)*pi/4
        wq=wq/2
        v=a['mt%d'%group][e-a['starts'][group]]
        smallest_p=min(smallest_p,v.min())
        ww=max(ww,abs(wq@v[:-1]+v[-1]/2-1))
        U=np.cos(t[:,None]*j)
        V=np.column_stack((np.sin(t[:,None]*j),np.full(m0,pi/4)))
        G=np.zeros((N,N))
        G[:L,:L]=U.T@(U*(2*wq/v[:-1])[:,None])
        G[L,L]=1/v[-1]
        G[m:,m:]=V.T@(V*(2*wq/v[:-1])[:,None])
        T=cholesky(G,lower=True)
        B=f[e]*wedge(P[0],Q[0])
        for l in range(1,L):
            B+=a['ts'][l]*wedge(P[l],Q[l])
        jj=np.r_[j,1]
        H=a['h'][i+side]
        dH=(a['h'][i+1]-a['h'][i])/d[i]
        B+=wedge(P[0],(H+x*dH)@Q[1:])+wedge((H*jj[1:])@P[1:],Q[0])
        if 'g' in a and i:
            if 'g5' in a:
                p=b1*np.sqrt(2/(1+a0))*z; q=-b2*z**2
            else:p=z; q=z*0
            z3=(a0**3/3+(1-a0*a0)*p)/(3*a0)
            z5=(a0**5/5+(1-a0*a0)*(a0*a0*p+q))/(5*a0)
        else:z3=z5=np.array([0j])
        for j0,(X3,X5) in enumerate(zip(z3,z5)):
            C=B.copy()
            for mode,s,X in [(3,'',X3),(5,'5',X5)]:
                if 'g'+s not in a:continue
                l=(mode-1)//2
                g=a['g'+s][i+side]
                dg=(a['g'+s][i+1]-a['g'+s][i])/d[i]
                k=a['k'+s][i+side]
                dk=(a['k'+s][i+1]-a['k'+s][i])/d[i]
                C+=wedge(P[0],x*(X.real*dg@Q+X.imag*dk@P[:L]))
                C+=wedge(P[l]+mode*X.imag*Q[0],g@Q)+wedge(Q[l]-mode*X.real*Q[0],k@P[:L])
                C+=wedge((X.real*g*jj)@P-(X.imag*k*j)@Q[:L],Q[0])
            ev=np.linalg.eigvalsh(1j*T.T@C@T)
            largest=max(largest,ev[-1]);least=min(least,1+ev[0])
    print(path,'action',32/pi*action,'largest eigenvalue',largest,'least margin',least,'max wt residual',ww,'smallest p',smallest_p)
for path in sys.argv[1:]:audit(path)
