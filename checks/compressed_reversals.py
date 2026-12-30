"""Floating-point computation; not part of the proof.

Upper bound for e_1(d) from a closed curve of length 2*pi+d that consists of two
reversals of length pi+d/2 each and touches the wall in both directions.
The curvature is an odd polynomial about the midpoint of a reversal, so the total
turning is 0 and the end of the arc must be minus its start. The second reversal is
a rotated mirror image of the first; the closed curve then closes up by itself.
"""
import math
import numpy as np
from numpy.polynomial import legendre as leg
from scipy.optimize import minimize

NODES, WEIGHTS = leg.leggauss(200)


class Family:
    def __init__(self, terms):
        self.unit = [np.eye(2 * terms)[2 * k + 1] for k in range(terms)]
        self.prim = [leg.legint(u) for u in self.unit]
        self.norm = np.array([2 / (4 * k + 3) for k in range(terms)])
        self.at_nodes = self.angle(NODES)

    def angle(self, t):
        return np.array([leg.legval(t, p) - leg.legval(-1, p) for p in self.prim])

    def excess(self, c, length):
        return length / 2 * np.sum(self.norm * c * c) - length

    def closing(self, c, length):
        tangent = 1j * np.exp(1j * length / 2 * (self.at_nodes.T @ c))
        gap = length / 2 * np.sum(WEIGHTS * tangent) + 2
        return np.array([gap.real, gap.imag])

    def solve(self, length, start):
        r = minimize(self.excess, start, args=(length,), method="SLSQP",
                     constraints={"type": "eq", "fun": self.closing, "args": (length,)},
                     options={"ftol": 1e-15, "maxiter": 5000})
        assert np.abs(self.closing(r.x, length)).max() < 1e-10
        return r.x, r.fun

    def largest_radius(self, c, length, n=20001):
        t = np.linspace(-1, 1, n)
        tangent = 1j * np.exp(1j * length / 2 * (self.angle(t).T @ c))
        z = 1 + np.concatenate([[0], np.cumsum((tangent[1:] + tangent[:-1]) / 2)]) * length / (n - 1)
        return np.abs(z).max()


results = []
for terms in (9, 12):
    fam = Family(terms)
    guess = np.zeros(terms)
    guess[:3] = -2.87, 2.11, -0.15
    # 3.20826 is the length of the optimal reversal (Section 6.3 of the paper)
    A = fam.solve(3.20826, guess)[1]
    print(f"{terms} terms: 2A = {2*A:.9f}")
    row = []
    for d in (0.1015, 0.1143, 0.115, 0.1158, 0.1217):
        length = math.pi + d / 2
        c, f = fam.solve(length, guess)
        gap = 2 * (f - A)
        assert fam.largest_radius(c, length) < 1 + 1e-7
        row.append(gap)
        print(f"  d = {d}: excess of the closed curve minus 2A = {gap:.2e}")
    results.append(row)
assert np.allclose(*results, rtol=0.01, atol=0)
assert all(0 < g < 1e-5 for g in results[1])
print("ALL CHECKS PASSED (floating point)")
