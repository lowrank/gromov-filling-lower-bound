"""Independent numerical illustration of the angular Fourier and level formulas in loop.tex."""
import numpy as np
from math import pi
def replay(k=2,t=3/8,eps=0.01,N=1024,samples=64):
    c=1/np.sqrt(2)
    a=(np.arange(samples)+.5)*(2*pi/samples)
    th=(np.arange(N)+.5)*(2*pi*k/N)
    q=eps*np.sin(4*pi*(t-.25))**2 if .25<t<.5 else 0.
    y=t*np.cos(a[None,:]-th[:,None])+q*np.cos(3*a[None,:]-(1+1/k)*th[:,None])
    X=2*np.mean(np.exp(1j*a[None,:])*y,axis=1)
    Z=2*np.mean(np.exp(2j*a[None,:])*(2*y**2-1),axis=1)
    V=np.column_stack([X.real,X.imag,c*Z.real,c*Z.imag])
    dV=np.fft.ifft(np.fft.fft(V,axis=0)*(1j*np.fft.fftfreq(N,d=k/N)[:,None]),axis=0).real
    B=V.T@dV/N
    assert np.abs(B+B.T).max()<1e-14
    b=np.linalg.svd(B,compute_uv=False)[::2]
    P=2*(b[0]+2*b[1])
    nuc=2*sum(b)
    L=np.mean(np.linalg.norm(dV,axis=1))**2
    p=2*t*q
    assert abs(P-(t*t+4*c**2*t**4+2*c**2*p*p/k))<1e-13
    assert nuc<=L+1e-13
    if q:
        assert P-L >= c*c*p*p*(2/k-1/k**2)-1e-13
    else:
        assert abs(P-L)<1e-13
    print(f'k={k} t={t:.4f} eps={eps:g} Phi^2={P:.12f} L^2={L:.12f} nuclear={nuc:.12f} gap={P-L:.10g}')
if __name__=='__main__':
    for t in [.1,.25,.375,.5,.95,1.]: replay(1,t=t,eps=0.)
    for k in [2,3,4,8]: replay(k)
