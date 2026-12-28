"""Finite difference test of the derivatives in Section 5."""
import numpy as np
def f(z,th,a):
    p=(z*np.cos(a-th)+1j*np.sin(a-th))
    p/=abs(p)
    s=(1-z)/(1+z)
    return (sum((-s)**j*(1-j/4)*p**(-3-2*j) for j in range(4))*(1-s*s)**1.5*np.exp(-3j*th)).real
for z in [.8,.3,.05,.015]:
    th=.41
    rho=(1-z*z)**.5
    t=rho/z
    psi=2*np.pi*np.arange(65536)/65536
    a=th+np.angle(np.cos(psi)+1j*z*np.sin(psi))
    s=(1-z)/(1+z)
    h=z*1e-5
    x=-rho*(f(z+h,th,a)-f(z-h,th,a))/(2*h)
    y=(f(z,th+h,a)-f(z,th-h,a))/(2*rho*h)
    def phi(j):
        return (1-s*s)**1.5*s**j*np.exp(-3j*th)
    def H(j):return (-1)**j*max(1-j/4,0)*phi(j)
    for j in range(5):
        k=3+2*j
        E=np.mean((x-1j*y)*np.exp(1j*k*psi))
        N=np.mean((x+1j*y)*np.exp(1j*k*psi))
        E0=t*(((-1)**j*max(1-j/4,0)*j/2*phi(j-1)+(k-2)/4*H(j-1)) if j>0 else 0)
        N0=-t*((-1)**j*max(1-j/4,0)*(j+3)/2*phi(j+1)+(k+2)/4*H(j+1))
        assert max(abs(E-E0),abs(N-N0))<1e-7
print('Fourier derivatives matched')
