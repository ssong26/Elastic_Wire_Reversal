#!/usr/bin/env python3
"""Exact rational checks of the elementary numerical inequalities in the paper.
Standard library only. Run: python -B check_constants.py"""
from fractions import Fraction as Q
from math import comb


def check(name, lhs, rhs):
    """Raise unless lhs < rhs (exact rational numbers)."""
    if not lhs < rhs:
        raise RuntimeError("FAILED: " + name)
    print(f"[PASS] {name}   (margin {float(rhs - lhs):.3g})")


def atan_inv(n, terms):
    """Partial sum of arctan(1/n); an upper bound for odd terms, a lower bound for even terms."""
    return sum(Q((-1) ** j, (2 * j + 1) * n ** (2 * j + 1)) for j in range(terms))


# Machin: pi = 16 arctan(1/5) - 4 arctan(1/239)
pi_lo = 16 * atan_inv(5, 16) - 4 * atan_inv(239, 15)
pi_hi = 16 * atan_inv(5, 15) - 4 * atan_inv(239, 16)
check("pi enclosure is narrow", pi_hi - pi_lo, Q(1, 10 ** 15))

d1, d2 = Q("0.1143"), Q("0.1158")
twoA_lo, twoA_hi, twoL_lo, twoL_hi = Q("15.29794"), Q("15.33378"), Q("6.41482"), Q("6.41812")

# C_2(d) = 36 pi^2/(4 pi + d) - (4 pi + d) increases with pi
p = pi_lo
check("C_2(0.1158) > 15.33399", Q("15.33399"), 36 * p * p / (4 * p + d2) - 4 * p - d2)
check("15.33399 > 15.33378", twoA_hi, Q("15.33399"))
check("2 pi + 0.1158 < 6.41482", 2 * pi_hi + d2, twoL_lo)
check("4 pi + 0.1143 > 6.41812", twoL_hi, 4 * pi_lo + d1)
check("4 pi + 0.1158 - 6.41482 < 2 pi", 2 * pi_hi + d2, twoL_lo)
check("31.6^3 * 0.1143 > 15.33378^3", twoA_hi ** 3, Q("31.6") ** 3 * d1)
check("14 pi/3 < 14.67", 14 * pi_hi / 3, Q("14.67"))
check("14.67 < 15.29794", Q("14.67"), twoA_lo)

# Constants in the existence proof for the optimal reversal.
# K(1/sqrt 2) = (pi/2) sum_j binom(2j,j)^2/32^j; the terms with j >= 24 sum to at most 2^-23.
K_hi = pi_hi / 2 * (sum(Q(comb(2 * j, j) ** 2, 32 ** j) for j in range(24)) + Q(1, 2 ** 23))
check("K(1/sqrt 2) < 1.8541", K_hi, Q("1.8541"))
k2 = Q(1, 2) * (1 - Q(1, 98))
check("(1 - 1/98)/2 > 0.4948", Q("0.4948"), k2)
check("(pi/4) k^2 > 0.3886", Q("0.3886"), pi_lo / 4 * k2)
check("28*0.3886 - 2*1.8541/14 > 10.6", Q("10.6"), 28 * Q("0.3886") - 2 * Q("1.8541") / 14)
check("10.6 - 1/24 > 10.5", Q("10.5"), Q("10.6") - Q(1, 24))
check("3 pi + pi/50 < 9.5", 3 * pi_hi + pi_hi / 50, Q("9.5"))
check("98^2 - 2.44^2 > 96^2", Q(96 ** 2), Q(98 ** 2) - Q("2.44") ** 2)
print("ALL CONSTANT CHECKS PASSED")
