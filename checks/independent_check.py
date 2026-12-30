# Independent floating-point check for PC-90989, n=2 (not a proof). numpy + scipy.
import numpy as np
from scipy.special import ellipk,ellipe,ellipkinc,ellipeinc
from scipy.integrate import solve_ivp
from scipy.optimize import brentq,fsolve
pi=np.pi
def dim(k,p,N=1,sg=1):
    m=k*k;K=ellipk(m);E=ellipe(m);F=ellipkinc(p,m);G=ellipeinc(p,m);dn=np.sqrt(1-m*np.sin(p)**2)
    c=2/(k*np.sin(p)*dn)*(sg*N*(2*E-K)+G-F/2)
    l=4/c*(2*N*K+sg*F); En=4*c*(2*N*(E-(1-m)*K)+sg*(G-(1-m)*F))
    return c,l,En-l,l-sg*4*np.arcsin(k*np.sin(p))
P=np.linspace(1e-3,pi/2-1e-4,400)[None]
for N in (1,2,3):
    k=np.linspace(1e-3,.777,400)[:,None]; c,l,e,d=dim(k,P,N)
    ok=(c*k*np.cos(P)>=1)&(c**2/2*(2*k*k-1)<=1)&(d>0)&(e<=15.33378)
    print('lam<=1',N,np.where(ok,e/np.cbrt(np.where(d>0,d,1)),np.inf).min())
for sg in (1,-1):
    for N in (1,2):
        k=np.linspace(.7072,.99999,800)[:,None]; c,l,e,d=dim(k,P,N,sg); cs=np.where(c>0,c,1)
        ok=(c>0)&(c*k*np.cos(P)>=1)&(c**2/2*(2*k*k-1)>1)&(1-2*k*k*np.sin(P)**2-4*k/cs*(1+np.cos(P))>=-1)
        print('lam>1',sg,N,np.where(ok,e,np.inf).min())
def ode(a,L):
    f=lambda s,z:[np.cos(z[2]),np.sin(z[2]),z[3],z[4],(-z[3]-z[3]**3)/2,z[3]**2]
    return solve_ivp(f,(0,L),[1,0,pi/2,1,a,0],method='DOP853',rtol=1e-10,atol=1e-11).y[:,-1]
def S(v):
    z=ode(*v); return [np.cos(z[2])-z[1],np.sin(z[2])+z[0]]
v=fsolve(S,(3,3.2)); A2=2*(ode(*v)[5]-v[1]); print('2A',A2,'2L',2*v[1])
C=lambda n,d:4*pi-2*d+(2*pi-d)**2/(2*pi*n+d)
print('C2',C(2,.115),C(2,.1158),'C2=2A at',brentq(lambda d:C(2,d)-A2,.05,.3))
def bd(k):
    p=brentq(lambda p:dim(k,p)[0]*k*np.cos(p)-1,.8,1.5705); return dim(k,p)
k=brentq(lambda k:bd(k)[2]-A2,.35,.5); print('one dimple = 2A at d',bd(k)[3])
