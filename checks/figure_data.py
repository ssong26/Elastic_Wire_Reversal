"""Floating-point data for Figure 1 (not part of the proof). Needs numpy and scipy.
Usage: python figure_data.py OUTPUT.txt"""
import sys
import numpy as np
from scipy.special import ellipk, ellipe, ellipkinc, ellipeinc
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
pi = np.pi
def G(k):
    c = np.sqrt(2/(1-2*k*k)); p = np.arccos(1/(c*k)); m = k*k; ca = 2*(1-2*m)
    return 4/c*(ellipe(m)-ellipk(m)/2+ellipeinc(p, m)-ellipkinc(p, m)/2)-np.sqrt(1-ca**2)
k = brentq(G, .6, .7); m = k*k; c = np.sqrt(2/(1-2*m)); p = np.arccos(1/(c*k))
al = np.arccos(2*(1-2*m)); L = 4/c*(ellipk(m)+ellipkinc(p, m)); F = c*c/2
s = solve_ivp(lambda s, z: [np.cos(z[2]), np.sin(z[2]), z[3], z[4], -(z[3]+z[3]**3)/2], (0, L),
              [np.cos(al), -np.sin(al), pi/2-al, 1, F*np.sin(al)/2],
              method="DOP853", rtol=1e-11, atol=1e-12, dense_output=True)
Z = s.sol(np.linspace(0, L, 61)); z1 = Z[0]+1j*Z[1]
q = (4*pi+.115-2*L)/2; z2 = np.conj(z1)*np.exp(1j*(pi-2*al-q))
fmt = lambda z: " ".join("(%.4f,%.4f)" % (a.real, a.imag) for a in z)
def dimple(k, p):
    m = k*k; K = ellipk(m); E = ellipe(m); f = ellipkinc(p, m); g = ellipeinc(p, m)
    dn = np.sqrt(1-m*np.sin(p)**2)
    c = 2/(k*np.sin(p)*dn)*(2*E-K+g-f/2); l = 4/c*(2*K+f)
    return c, l, 4*c*(2*(E-(1-m)*K)+g-(1-m)*f)-l, l-4*np.arcsin(k*np.sin(p))
def free(k):  # wall curvature equal to 1 at both ends
    return dimple(k, brentq(lambda p: dimple(k, p)[0]*k*np.cos(p)-1, .8, 1.5705))
ds = np.linspace(.09, .13, 17)
D = [(d, free(brentq(lambda k: free(k)[3]-d, .3, .55))[2]) for d in ds]
C = [(d, 4*pi-2*d+(2*pi-d)**2/(4*pi+d)) for d in ds]
pr = lambda T: " ".join("(%.4f,%.4f)" % t for t in T)
with open(sys.argv[1], "w") as h:
    h.write("CORE1 %s\nCORE2 %s\nDIM %s\nC2 %s\n" % (fmt(z1), fmt(z2), pr(D), pr(C)))
