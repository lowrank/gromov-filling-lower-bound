from joint import Pos
import numpy as np
import sys
from math import pi
def audit(f):
    P=Pos(f,template=np.eye(4))
    delta=[];t=np.exp(2j*np.arange(64)*pi/64)
    v0=np.load(f);vv=v0['template']
    for e in range(2*P.n):
        a=P.r[e//2]
        G=P.groups[P.gof[e]]
        L=P.factor(e,P.p[e,:G.m])
        Li=np.linalg.inv(L)
        Bs=[P.bmat(C,P.local(P.h,P.f,e)) for X,Y,C,CT in [P.cen[e]]+P.tests[e]]
        if len(Bs)==1:Bs=Bs*5
        M=Li.T@Li+1j*Bs[0]
        W=np.array([0,P.Lx]);J=np.delete(np.arange(P.N),W)
        Minv=np.linalg.inv(M[np.ix_(J,J)])
        off=np.array([M[np.ix_(W,J)]]+[1j*(B-Bs[0])[np.ix_(W,J)] for B in Bs[1:]])
        center=np.array([M[np.ix_(W,W)]]+[1j*(B-Bs[0])[np.ix_(W,W)] for B in Bs[1:]])
        K=-np.einsum('abj,jk,cdk->acbd',off,Minv,off.conj(),optimize=True)
        K[:,0,:,:]+=center
        alpha=np.sqrt(2/(1+a))
        def test(p,q):
            X=np.column_stack((np.ones(p.size),p.real,p.imag,q.real,q.imag))
            A=np.einsum('abij,na,nb->nij',K,X,X,optimize=True)
            val=A[:,0,0].real*A[:,1,1].real-A[:,0,1].real**2
            if np.min(val)<0 or np.min(A[:,0,0].real)<0:
                k=val.argmin(); print("no f",e,a,"det max over f",val[k],p[k]*alpha,q[k]);return np.nan
            df=np.sqrt(val)-A[:,0,1].imag
            return np.min(df)
        x=t.repeat(len(t));y=np.tile(t,len(t))
        # direct pair (p,q), correct normalized p by alpha
        delta.append([test(vv[:,0]+1j*vv[:,1],vv[:,2]+1j*vv[:,3]),test(t,-t*t),test(t/alpha,-a*t*t),test(x/alpha,a*a*(y-x)-a*y*y)])
    delta=np.array(delta)
    d=dict(v0); d["f"]=d["f"]+delta[:,0]*.995; np.savez(sys.argv[2],**d)
    print("infeasible count",np.isnan(delta).sum(0))
    obj=(P.w@P.f+(P.lin*P.h).sum()+P.ext)*32/pi
    print('vertex, continuum-dilation, true paired circle, independent circles')
    print('obj',obj,'gain',P.w@delta*32/pi,'net',obj+P.w@delta*32/pi)
    print('negative count',np.sum(delta<0,axis=0),'worst',delta.min(0))
audit(sys.argv[1])
