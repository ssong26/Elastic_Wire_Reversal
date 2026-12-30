#!/usr/bin/env python3
"""Interval arithmetic library, and bounds for excursions that hold for all n.
Run: python -B verify_proof.py"""

import math
from dataclasses import dataclass
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR


def check(cond: bool, msg: str = "Certificate check failed") -> None:
    """Active certificate assertion (cannot be stripped by python -O)."""
    if not cond:
        raise RuntimeError(msg)


def fmt_lo(x: float, digits: int) -> str:
    """Directed decimal formatting for a lower bound (always rounds down)."""
    q = Decimal(10) ** (-digits)
    return str(Decimal.from_float(x).quantize(q, rounding=ROUND_FLOOR))


def fmt_hi(x: float, digits: int) -> str:
    """Directed decimal formatting for an upper bound (always rounds up)."""
    q = Decimal(10) ** (-digits)
    return str(Decimal.from_float(x).quantize(q, rounding=ROUND_CEILING))


def dn_val(x: float, ulps: int = 1) -> float:
    for _ in range(ulps):
        x = math.nextafter(x, -math.inf)
    return x


def up_val(x: float, ulps: int = 1) -> float:
    for _ in range(ulps):
        x = math.nextafter(x, math.inf)
    return x


def _sqrt_lo(x: float) -> float:
    """Certified lower bound on sqrt(x) for x >= 0, verified via IEEE-754 multiplication."""
    if x == 0.0:
        return 0.0
    lo = math.sqrt(x)
    while up_val(lo * lo) > x:
        lo = dn_val(lo)
    return lo


def _sqrt_hi(x: float) -> float:
    """Certified upper bound on sqrt(x) for x >= 0, verified via IEEE-754 multiplication."""
    if x == 0.0:
        return 0.0
    hi = math.sqrt(x)
    while dn_val(hi * hi) < x:
        hi = up_val(hi)
    return hi


def _cbrt_lo(x: float) -> float:
    """Certified lower bound on x^(1/3) for x > 0, verified via IEEE-754 multiplication."""
    lo = math.cbrt(x) if hasattr(math, "cbrt") else (x ** (1.0 / 3.0))
    while up_val(up_val(lo * lo) * lo) > x:
        lo = dn_val(lo)
    return lo


def _cbrt_hi(x: float) -> float:
    """Certified upper bound on x^(1/3) for x > 0, verified via IEEE-754 multiplication."""
    hi = math.cbrt(x) if hasattr(math, "cbrt") else (x ** (1.0 / 3.0))
    while dn_val(dn_val(hi * hi) * hi) < x:
        hi = up_val(hi)
    return hi


# Precomputed outward-rounded enclosures of 1 / n! for n = 0..22 (using IEEE-754 division)
_INV_FACT_LO = [0.0] * 23
_INV_FACT_HI = [0.0] * 23
_f = 1
for _n in range(23):
    if _n > 1:
        _f *= _n
    _q = 1.0 / float(_f)
    if _f == 1:
        _INV_FACT_LO[_n] = 1.0
        _INV_FACT_HI[_n] = 1.0
    else:
        _INV_FACT_LO[_n] = dn_val(_q)
        _INV_FACT_HI[_n] = up_val(_q)


def _sin_pt(t: float) -> tuple[float, float]:
    """Certified enclosure of sin(t) for t in [0, 1.6] via alternating Taylor series.
    For t <= 1.6, term magnitudes t^(2k+1)/(2k+1)! strictly decrease for k >= 0, so
    truncating at k=9 (-t^19/19!) gives a strict lower bound and k=10 (+t^21/21!) a strict upper bound."""
    if t == 0.0:
        return (0.0, 0.0)
    u_lo = dn_val(t * t)
    u_hi = up_val(t * t)
    p_lo = t
    p_hi = t
    s_lo = t
    s_hi = t
    for k in range(1, 11):
        p_lo = dn_val(p_lo * u_lo)
        p_hi = up_val(p_hi * u_hi)
        n = 2 * k + 1
        t_lo = dn_val(p_lo * _INV_FACT_LO[n])
        t_hi = up_val(p_hi * _INV_FACT_HI[n])
        if k % 2 == 1:
            s_lo = dn_val(s_lo - t_hi)
            s_hi = up_val(s_hi - t_lo)
        else:
            if k < 10:
                s_lo = dn_val(s_lo + t_lo)
            s_hi = up_val(s_hi + t_hi)
    return (max(0.0, s_lo), min(1.0, s_hi))


def _cos_pt(t: float) -> tuple[float, float]:
    """Certified enclosure of cos(t) for t in [0, 1.6] via alternating Taylor series.
    For t <= 1.6, term magnitudes t^(2k)/(2k)! strictly decrease for k >= 1, so
    truncating at k=11 (-t^22/22!) gives a strict lower bound and k=10 (+t^20/20!) a strict upper bound."""
    if t == 0.0:
        return (1.0, 1.0)
    u_lo = dn_val(t * t)
    u_hi = up_val(t * t)
    p_lo = 1.0
    p_hi = 1.0
    s_lo = 1.0
    s_hi = 1.0
    for k in range(1, 12):
        p_lo = dn_val(p_lo * u_lo)
        p_hi = up_val(p_hi * u_hi)
        n = 2 * k
        t_lo = dn_val(p_lo * _INV_FACT_LO[n])
        t_hi = up_val(p_hi * _INV_FACT_HI[n])
        if k % 2 == 1:
            s_lo = dn_val(s_lo - t_hi)
            if k < 11:
                s_hi = up_val(s_hi - t_lo)
        else:
            s_lo = dn_val(s_lo + t_lo)
            s_hi = up_val(s_hi + t_hi)
    return (s_lo, min(1.0, s_hi))


@dataclass(frozen=True)
class IV:
    """Outward-rounded IEEE-754 interval arithmetic (assumes IEEE-754 <= 0.5 ULP for +, -, *, /)."""
    lo: float
    hi: float

    @staticmethod
    def pt(x: float) -> "IV":
        return IV(x, x)

    @staticmethod
    def frac(a: int, b: int) -> "IV":
        check(b != 0, "Zero denominator in IV.frac")
        v = a / b
        if a == int(v) * b:
            return IV(v, v)
        return IV(dn_val(v), up_val(v))

    def __add__(self, o: "IV") -> "IV":
        return IV(dn_val(self.lo + o.lo), up_val(self.hi + o.hi))

    def __sub__(self, o: "IV") -> "IV":
        return IV(dn_val(self.lo - o.hi), up_val(self.hi - o.lo))

    def __neg__(self) -> "IV":
        return IV(-self.hi, -self.lo)

    def __mul__(self, o: "IV") -> "IV":
        if (self.lo == 0.0 and self.hi == 0.0) or (o.lo == 0.0 and o.hi == 0.0):
            return IV(0.0, 0.0)
        ps = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return IV(dn_val(min(ps)), up_val(max(ps)))

    def sqr(self) -> "IV":
        if self.lo <= 0.0 <= self.hi:
            return IV(0.0, up_val(max(self.lo * self.lo, self.hi * self.hi)))
        a, b = self.lo * self.lo, self.hi * self.hi
        return IV(dn_val(min(a, b)), up_val(max(a, b)))

    def sqrt(self) -> "IV":
        check(self.lo >= 0.0, f"sqrt of negative interval {self}")
        return IV(_sqrt_lo(self.lo), _sqrt_hi(self.hi))

    def inv(self) -> "IV":
        check(self.lo > 0.0 or self.hi < 0.0, f"div by 0 interval {self}")
        return IV(dn_val(1.0 / self.hi), up_val(1.0 / self.lo))

    def __truediv__(self, o: "IV") -> "IV":
        return self * o.inv()


# Self-certified enclosures of pi/2, pi, 2*pi, 4*pi via cos(HALF_PI.lo) > 0 > cos(HALF_PI.hi):
HALF_PI = IV(1.57079632679489, 1.57079632679490)
check(_cos_pt(HALF_PI.lo)[0] > 0.0 and _cos_pt(HALF_PI.hi)[1] < 0.0, "HALF_PI certification failed")
PI = IV.pt(2.0) * HALF_PI
TWO_PI = IV.pt(2.0) * PI
FOUR_PI = IV.pt(4.0) * PI


def iv_cbrt(x: IV) -> IV:
    """Certified enclosure of x^(1/3) for x > 0, verified via exact IEEE-754 cubing."""
    check(x.lo > 0.0, f"cbrt of nonpositive interval {x}")
    return IV(_cbrt_lo(x.lo), _cbrt_hi(x.hi))


def iv_sin(x: IV) -> IV:
    """Certified enclosure of sin(x) for x subset [0, pi/2] (monotone increasing).
    Clamping x.hi to HALF_PI.hi is sound because the enclosed mathematical angle lies in [0, pi/2]."""
    check(x.lo >= 0.0 and x.hi <= HALF_PI.hi + 1e-12, f"iv_sin domain error: {x}")
    lo = _sin_pt(x.lo)[0] if x.lo > 0.0 else 0.0
    hi = 1.0 if x.hi >= HALF_PI.lo else _sin_pt(x.hi)[1]
    return IV(lo, hi)


def iv_cos(x: IV) -> IV:
    """Certified enclosure of cos(x) for x subset [0, pi/2] (monotone decreasing).
    Clamping lo=0 when x.hi >= HALF_PI.lo is sound because the enclosed mathematical angle lies in [0, pi/2]."""
    check(x.lo >= 0.0 and x.hi <= HALF_PI.hi + 1e-12, f"iv_cos domain error: {x}")
    lo = 0.0 if x.hi >= HALF_PI.lo else max(0.0, _cos_pt(x.hi)[0])
    hi = 1.0 if x.lo == 0.0 else _cos_pt(x.lo)[1]
    return IV(lo, hi)


def iv_asin(x: IV) -> IV:
    """Certified enclosure of arcsin(x) for x subset [0, 1], verified directly against certified _sin_pt."""
    check(x.lo >= 0.0 and x.hi <= 1.0, f"iv_asin domain error: {x}")
    if x.lo == 0.0:
        lo = 0.0
    else:
        lo = min(HALF_PI.lo, math.asin(x.lo))
        while lo > 0.0 and _sin_pt(lo)[1] > x.lo:
            lo = dn_val(lo)
    if x.hi >= 1.0:
        hi = HALF_PI.hi
    else:
        hi = min(HALF_PI.lo, math.asin(x.hi))
        while hi < HALF_PI.hi and _sin_pt(hi)[0] < x.hi:
            hi = up_val(hi)
        hi = min(hi, HALF_PI.hi)
    return IV(lo, hi)


def iv_acos(x: IV) -> IV:
    """Certified enclosure of arccos(x) for x subset [0, 1], verified directly against certified _cos_pt."""
    check(x.lo >= 0.0 and x.hi <= 1.0, f"iv_acos domain error: {x}")
    if x.hi >= 1.0:
        lo = 0.0
    else:
        lo = min(HALF_PI.lo, math.acos(x.hi))
        while lo > 0.0 and _cos_pt(lo)[0] < x.hi:
            lo = dn_val(lo)
    if x.lo == 0.0:
        hi = HALF_PI.hi
    else:
        hi = min(HALF_PI.lo, math.acos(x.lo))
        while hi < HALF_PI.hi and _cos_pt(hi)[1] > x.lo:
            hi = up_val(hi)
        hi = min(hi, HALF_PI.hi)
    return IV(lo, hi)


# ==============================================================================
# 1. CERTIFY LEMMA 2.2 (NO REVERSALS HJB CALIBRATION)
# ==============================================================================
def certify_no_reversals() -> None:
    c1 = IV.frac(-12, 5)
    c2 = IV.frac(29, 20)
    c3 = IV.frac(17, 10)
    c4 = IV.frac(-29, 10)
    c5 = IV.frac(-29, 10)
    c6 = IV.frac(-1, 2)
    c7 = IV.frac(-1, 4)
    c8 = IV.frac(1, 2)

    two = IV.pt(2.0)
    three = IV.pt(3.0)
    quarter = IV.pt(0.25)
    one = IV.pt(1.0)

    def eval_box(h: IV, x: IV) -> IV:
        h2 = h.sqr()
        q = one - h2
        q = IV(max(0.0, q.lo), q.hi)
        sq = q.sqrt()
        x2 = x.sqr()
        xh = x * h

        A_p = two * xh * (c3 + c7 * q)
        B_p = c2 + three * c4 * x2 + q * (c6 + three * c8 * x2)
        A_h = -two * xh * (c2 + two * c6 * q + c8 * x2 * q)
        B_h = c1 + c3 * x2 + c5 * q + c7 * x2 * (one - three * h2)

        gp = sq * A_p + q * B_p
        phgh = xh * (A_h + sq * B_h)
        arg = h * A_p + sq * (h * B_p - x * A_h) - q * x * B_h
        return gp + phgh + quarter * arg.sqr() - one

    # Since g(p, h) is odd in (p, h), HJB / (1 - h^2) is invariant under (h, x) -> (-h, -x),
    # so certifying h in [0, 1], x in [-1, 1] certifies all of [-1, 1]^2.
    stack = [(IV(0.0, 1.0), IV(-1.0, 1.0))]
    max_hi = -1e9
    boxes_checked = 0
    while stack:
        h_iv, x_iv = stack.pop()
        val = eval_box(h_iv, x_iv)
        if val.hi < 0.0:
            boxes_checked += 1
            if val.hi > max_hi:
                max_hi = val.hi
            continue
        dh = h_iv.hi - h_iv.lo
        dx = x_iv.hi - x_iv.lo
        check(max(dh, dx) > 1e-6, f"No-reversals HJB failed near h={h_iv}, x={x_iv}, val={val}")
        if dh >= dx:
            mid = 0.5 * (h_iv.lo + h_iv.hi)
            stack.append((IV(h_iv.lo, mid), x_iv))
            stack.append((IV(mid, h_iv.hi), x_iv))
        else:
            mid = 0.5 * (x_iv.lo + x_iv.hi)
            stack.append((h_iv, IV(x_iv.lo, mid)))
            stack.append((h_iv, IV(mid, x_iv.hi)))

    lb = (-IV.frac(4, 3) * c1 - IV.frac(16, 15) * c5)
    check(lb.lo > TWO_PI.hi, f"Lower bound {lb} not > 2*pi")
    print(f"[PASS] Reversal calibration (not used in the paper): certified HJB/(1-h^2) <= {fmt_hi(max_hi, 7)} < 0 "
          f"over all (h,x) in [-1,1]^2 in {boxes_checked} boxes; "
          f"1-reversal bound = 472/75 >= {fmt_lo(lb.lo, 6)} > 2*pi.")


# ==============================================================================
# CERTIFIED ELLIPTIC INTEGRAL BOUNDS (FULLY OUTWARD-ROUNDED MONOTONE RIEMANN SUMS)
# ==============================================================================
def ellip_F_iv(phi: IV, k: IV, N: int = 200) -> IV:
    """Certified enclosure of F(phi, k) for phi in [0, pi/2], k in [0, 1).
    Integrand 1/sqrt(1 - k^2 sin^2 t) is nonnegative and nondecreasing in t, phi, and k."""
    if phi.hi == 0.0:
        return IV.pt(0.0)
    k2 = k.sqr()
    one = IV.pt(1.0)
    N_iv = IV.pt(float(N))
    # Lower bound at (phi.lo, k.lo) via left Riemann sum
    d_lo = IV.pt(phi.lo) / N_iv
    lo_sum = IV.pt(0.0)
    if phi.lo > 0.0:
        k2_lo = IV.pt(k.lo).sqr()
        for i in range(N):
            t0 = IV.pt(phi.lo) * IV.pt(float(i)) / N_iv
            f0 = (one - k2_lo * iv_sin(t0).sqr()).sqrt().inv()
            lo_sum = lo_sum + d_lo * f0
    # Upper bound at (phi.hi, k.hi) via right Riemann sum
    d_hi = IV.pt(phi.hi) / N_iv
    hi_sum = IV.pt(0.0)
    k2_hi = IV.pt(k.hi).sqr()
    for i in range(N):
        t1 = IV.pt(phi.hi) * IV.pt(float(i + 1)) / N_iv
        t1 = IV(t1.lo, min(t1.hi, HALF_PI.hi))
        f1 = (one - k2_hi * iv_sin(t1).sqr()).sqrt().inv()
        hi_sum = hi_sum + d_hi * f1
    return IV(lo_sum.lo, hi_sum.hi)


def ellip_E_iv(phi: IV, k: IV, N: int = 200) -> IV:
    """Certified enclosure of E(phi, k) for phi in [0, pi/2], k in [0, 1).
    Integrand sqrt(1 - k^2 sin^2 t) is nonnegative, nonincreasing in t and k, and nondecreasing in phi."""
    if phi.hi == 0.0:
        return IV.pt(0.0)
    one = IV.pt(1.0)
    N_iv = IV.pt(float(N))
    # Lower bound at (phi.lo, k.hi) via right Riemann sum
    lo_sum = IV.pt(0.0)
    if phi.lo > 0.0:
        d_lo = IV.pt(phi.lo) / N_iv
        k2_hi = IV.pt(k.hi).sqr()
        for i in range(N):
            t1 = IV.pt(phi.lo) * IV.pt(float(i + 1)) / N_iv
            t1 = IV(t1.lo, min(t1.hi, HALF_PI.hi))
            f1 = (one - k2_hi * iv_sin(t1).sqr()).sqrt()
            lo_sum = lo_sum + d_lo * f1
    # Upper bound at (phi.hi, k.lo) via left Riemann sum
    d_hi = IV.pt(phi.hi) / N_iv
    hi_sum = IV.pt(0.0)
    k2_lo = IV.pt(k.lo).sqr()
    for i in range(N):
        t0 = IV.pt(phi.hi) * IV.pt(float(i)) / N_iv
        f0 = (one - k2_lo * iv_sin(t0).sqr()).sqrt()
        hi_sum = hi_sum + d_hi * f0
    return IV(lo_sum.lo, hi_sum.hi)


def ellip_EmK_iv(phi: IV, k: IV, N: int = 200) -> IV:
    """Certified enclosure of E(phi,k) - (1-k^2)*F(phi,k) = k^2 * int_0^phi cos^2(t)/dn(t) dt.
    Integrand is nonnegative, nonincreasing in t, and nondecreasing in phi and k."""
    if phi.hi == 0.0:
        return IV.pt(0.0)
    one = IV.pt(1.0)
    N_iv = IV.pt(float(N))
    # Lower bound at (phi.lo, k.lo) via right Riemann sum
    lo_sum = IV.pt(0.0)
    if phi.lo > 0.0:
        d_lo = IV.pt(phi.lo) / N_iv
        k2_lo = IV.pt(k.lo).sqr()
        for i in range(N):
            t1 = IV.pt(phi.lo) * IV.pt(float(i + 1)) / N_iv
            t1 = IV(t1.lo, min(t1.hi, HALF_PI.hi))
            f1 = k2_lo * iv_cos(t1).sqr() / (one - k2_lo * iv_sin(t1).sqr()).sqrt()
            lo_sum = lo_sum + d_lo * f1
    # Upper bound at (phi.hi, k.hi) via left Riemann sum
    d_hi = IV.pt(phi.hi) / N_iv
    hi_sum = IV.pt(0.0)
    k2_hi = IV.pt(k.hi).sqr()
    for i in range(N):
        t0 = IV.pt(phi.hi) * IV.pt(float(i)) / N_iv
        f0 = k2_hi * iv_cos(t0).sqr() / (one - k2_hi * iv_sin(t0).sqr()).sqrt()
        hi_sum = hi_sum + d_hi * f0
    return IV(lo_sum.lo, hi_sum.hi)


def ellip_EFhalf_iv(phi: IV, k: IV, N: int = 200) -> IV:
    """Certified enclosure of E(phi,k) - 0.5*F(phi,k) = int_0^phi (0.5 - k^2 sin^2 t)/dn(t) dt.
    Integrand is nonincreasing in t and nonincreasing in k!
    Evaluates for a narrow phi interval (monotone Riemann sum on [0, phi.lo] plus
    bounding the tail [phi.lo, phi.hi])."""
    if phi.hi == 0.0:
        return IV.pt(0.0)
    one = IV.pt(1.0)
    half = IV.pt(0.5)
    N_iv = IV.pt(float(N))

    def eval_at(p_val: float, k_val: float) -> IV:
        if p_val == 0.0:
            return IV.pt(0.0)
        d = IV.pt(p_val) / N_iv
        k2 = IV.pt(k_val).sqr()
        ls = IV.pt(0.0)
        hs = IV.pt(0.0)
        for i in range(N):
            t0 = IV.pt(p_val) * IV.pt(float(i)) / N_iv
            t1 = IV.pt(p_val) * IV.pt(float(i + 1)) / N_iv
            t1 = IV(t1.lo, min(t1.hi, HALF_PI.hi))
            u0 = k2 * iv_sin(t0).sqr()
            u1 = k2 * iv_sin(t1).sqr()
            f0 = (half - u0) / (one - u0).sqrt()
            f1 = (half - u1) / (one - u1).sqrt()
            ls = ls + d * f1
            hs = hs + d * f0
        return IV(ls.lo, hs.hi)

    # Decreasing in k -> lo at k.hi, hi at k.lo.
    # For phi in [phi.lo, phi.hi], bound integrand on [phi.lo, phi.hi] by its values at endpoints:
    base_lo = eval_at(phi.lo, k.hi)
    base_hi = eval_at(phi.lo, k.lo)
    if phi.hi > phi.lo:
        dp = IV.pt(phi.hi) - IV.pt(phi.lo)
        u_hi = IV.pt(k.hi).sqr() * iv_sin(IV.pt(phi.hi)).sqr()
        f_min = (half - u_hi) / (one - u_hi).sqrt()
        u_lo = IV.pt(k.lo).sqr() * iv_sin(IV.pt(phi.lo)).sqr()
        f_max = (half - u_lo) / (one - u_lo).sqrt()
        tail_lo = IV.pt(min(0.0, (dp * f_min).lo))
        tail_hi = IV.pt(max(0.0, (dp * f_max).hi))
        return IV((base_lo + tail_lo).lo, (base_hi + tail_hi).hi)
    return IV(base_lo.lo, base_hi.hi)


# ==============================================================================
# 2. CERTIFY THEOREM B (lambda <= 1): E(I)/L > 3 for all k in (0, 0.777], N >= 1
# ==============================================================================
def certify_theorem_B() -> None:
    k_cap = IV.frac(777, 1000)
    check((IV.pt(16.0) * k_cap.sqr().sqr() - IV.pt(8.0) * k_cap.sqr() - IV.pt(1.0)).lo > 0.0,
          "Theorem B k_cap inequality failed")

    # Interval 0: (0, 0.45]: E/L >= pi * (2E(0.45) - K(0.45))^2 / K(0.45)
    k045 = IV.frac(9, 20)
    K_045 = ellip_F_iv(HALF_PI, IV.pt(k045.hi), 400)
    twoE_K_045 = IV.pt(2.0) * ellip_EFhalf_iv(HALF_PI, IV.pt(k045.hi), 400)
    val0 = PI * twoE_K_045.sqr() / K_045
    check(val0.lo > 3.0, f"Theorem B (0, 0.45] failed: {val0}")
    min_ratio = val0.lo

    intervals = [
        (k045.lo, 0.60, 0.707),
        (0.60, 0.70, 0.613),
        (0.70, 0.74, 0.579),
        (0.74, 0.76, 0.556),
        (0.76, k_cap.hi, 0.532),
    ]
    for k1f, k2f, p1f in intervals:
        k1, k2, p1 = IV.pt(k1f), IV.pt(k2f), IV.pt(p1f)
        EmK1 = ellip_EmK_iv(HALF_PI, k1, 400)
        K2 = ellip_F_iv(HALF_PI, k2, 400)
        avg_lb = EmK1 / K2
        twoE_K2 = IV.pt(2.0) * ellip_EFhalf_iv(HALF_PI, k2, 400)
        s1 = iv_sin(p1)
        check((IV.pt(2.0) * k2.sqr() * s1.sqr()).hi <= 1.0, f"Theorem B s1 check failed on [{k1f},{k2f}]")
        sdn_ub = s1 * (IV.pt(1.0) - k1.sqr() * s1.sqr()).sqrt()
        c_left = IV.pt(2.0) * twoE_K2 / (k2 * sdn_ub)
        ef_p1 = ellip_EFhalf_iv(p1, k2, 200)
        lb1 = IV.pt(min(ef_p1.lo, 0.5 * twoE_K2.lo))
        if (IV.pt(2.0) * k2.sqr()).hi <= 1.0:
            sin_ub = IV.pt(2.0) * k2 * (IV.pt(1.0) - k2.sqr()).sqrt()
        else:
            sin_ub = IV.pt(1.0)
        c_right = IV.pt(4.0) * (twoE_K2 + lb1) / sin_ub
        c_lb = IV.pt(min(c_left.lo, c_right.lo))
        ratio = c_lb.sqr() * avg_lb
        check(ratio.lo > 3.0, f"Theorem B [{k1f}, {k2f}] failed: {ratio}")
        min_ratio = min(min_ratio, ratio.lo)
    print(f"[PASS] Bound E > 3 length (lambda <= 1): certified E(I)/L >= {fmt_lo(min_ratio, 4)} > 3.0 "
          f"(hence e(I) > 2*L) on all of (0, 0.777], all N >= 1.")


# ==============================================================================
# 3. CERTIFY THEOREM A (lambda > 1): wavelike excursions (ALL cases, ALL N >= 1)
# ==============================================================================
def certify_theorem_A() -> None:
    one = IV.pt(1.0)
    two = IV.pt(2.0)
    four = IV.pt(4.0)
    eight = IV.pt(8.0)

    # 3a) Closed figure-8 elastica (2E(k8) = K(k8), k8 > 0.90):
    k09 = IV.frac(9, 10)
    twoE_K_09 = two * ellip_EFhalf_iv(HALF_PI, IV.pt(k09.hi), 400)
    check(twoE_K_09.lo > 0.0, "Figure-8 k8 > 0.90 check failed")
    K_09 = ellip_F_iv(HALF_PI, IV.pt(k09.lo), 400)
    ex_fig8 = K_09 * (IV.pt(16.0) * IV.pt(k09.lo) * (two * IV.pt(k09.lo).sqr() - one) - two / IV.pt(k09.lo))
    check(ex_fig8.lo > FOUR_PI.hi, f"Figure-8 bound failed: {ex_fig8}")

    # 3b) Symmetric y(a) = -sin(alpha) < 0:
    # Certify k >= 0.942 is impossible:
    k_cut = IV.frac(942, 1000)
    twoE_K_cut = two * ellip_EFhalf_iv(HALF_PI, IV.pt(k_cut.lo), 600)
    p_star_cut = iv_asin((two.sqrt() * IV.pt(k_cut.lo)).inv())
    ef_star_cut = ellip_EFhalf_iv(p_star_cut, IV.pt(k_cut.lo), 600)
    check((twoE_K_cut + ef_star_cut).hi < 0.0, f"Upper cutoff failed: {twoE_K_cut + ef_star_cut}")

    # Certify [0.86, 0.90] and [0.90, 0.942] using c >= 4*k1 and 1-period energy:
    min_ex_neg = 1e9
    for k1f, k2f in [(0.86, k09.lo), (k09.lo, k_cut.hi)]:
        k1, k2 = IV.pt(k1f), IV.pt(k2f)
        EmK1 = ellip_EmK_iv(HALF_PI, k1, 400)
        K2 = ellip_F_iv(HALF_PI, k2, 400)
        c_lb = four * k1
        ex = eight * c_lb * EmK1 - eight * K2 / c_lb
        check(ex.lo > FOUR_PI.hi, f"Theorem A neg [{k1f}, {k2f}] failed: {ex}")
        min_ex_neg = min(min_ex_neg, ex.lo)

    # Certify [1/sqrt(2), 0.86] on 10x12 boxes:
    k0_start = two.sqrt().inv().lo
    k_grid = [k0_start + (0.86 - k0_start) * i / 10.0 for i in range(11)]
    k_grid[10] = 0.86
    p_grid = [HALF_PI * IV.pt(float(i)) / IV.pt(12.0) for i in range(13)]
    p_grid[0] = IV.pt(0.0)
    p_grid[12] = HALF_PI
    for ik in range(10):
        k1, k2 = IV.pt(k_grid[ik]), IV.pt(k_grid[ik + 1])
        EmK1 = ellip_EmK_iv(HALF_PI, k1, 300)
        K2 = ellip_F_iv(HALF_PI, k2, 300)
        twoE_K2 = two * ellip_EFhalf_iv(HALF_PI, k2, 300)
        c_lam = (two / (two * k2.sqr() - one)).sqrt()
        inv_s2k1 = (two.sqrt() * k1).inv()
        p_star1 = iv_asin(IV(min(1.0, inv_s2k1.lo), min(1.0, inv_s2k1.hi)))
        for ip in range(12):
            pa, pb = p_grid[ip], p_grid[ip + 1]
            ca, cb = iv_cos(pa), iv_cos(pb)
            sa, sb = iv_sin(pa), iv_sin(pb)
            # c1(t) = 2k(1+t)/(1-k^2+k^2*t^2) is quasiconcave on [0, 1], so its min on [pa, pb] is at an endpoint.
            c1_a = two * k1 * (one + ca) / (one - k1.sqr() + k1.sqr() * ca.sqr())
            c1_b = two * k1 * (one + cb) / (one - k1.sqr() + k1.sqr() * cb.sqr())
            c1_lo = min(c1_a.lo, c1_b.lo)
            ef_a = ellip_EFhalf_iv(pa, k2, 100)
            ef_b = ellip_EFhalf_iv(pb, k2, 100)
            ef_lo = min(ef_a.lo, ef_b.lo)
            if pa.lo <= p_star1.hi and p_star1.lo <= pb.hi:
                sdn_hi = (two * k1).inv().hi
            else:
                sdn_a = sa * (one - k1.sqr() * sa.sqr()).sqrt()
                sdn_b = sb * (one - k1.sqr() * sb.sqr()).sqrt()
                sdn_hi = max(sdn_a.hi, sdn_b.hi)
            num_iv = twoE_K2 + IV.pt(ef_lo)
            c2_lo = (two * num_iv / (k2 * IV.pt(sdn_hi))).lo if num_iv.lo > 0.0 else 0.0
            c_lb = IV.pt(max(c_lam.lo, c1_lo, c2_lo))
            # Outer-arc excess energy on [0, phi0] is >= its truncation to [0, pa] since kappa = ck*cos(phi) >= k0 >= 1 on [0, phi0].
            EmK_pa = ellip_EmK_iv(pa, k1, 100)
            F_pa = ellip_F_iv(pa, k2, 100)
            outer_iv = four * c_lb * EmK_pa - four * F_pa / c_lb
            outer_lo = max(0.0, outer_iv.lo)
            ex = eight * c_lb * EmK1 - eight * K2 / c_lb + IV.pt(outer_lo)
            check(ex.lo > FOUR_PI.hi, f"Theorem A neg box [{k1},{k2}]x[{pa},{pb}] failed: {ex}")
            min_ex_neg = min(min_ex_neg, ex.lo)

    # 3c) Symmetric y(a) = +sin(alpha) > 0, N = 1: UNCONDITIONAL e(I) > 4*pi!
    # First certify k <= 0.85 is impossible:
    k_lo_pos = IV.frac(17, 20)
    twoE_K_lo = two * ellip_EFhalf_iv(HALF_PI, IV.pt(k_lo_pos.hi), 600)
    p_star_lo = iv_asin((two.sqrt() * IV.pt(k_lo_pos.hi)).inv())
    ef_star_lo = ellip_EFhalf_iv(p_star_lo, IV.pt(k_lo_pos.hi), 600)
    check((ef_star_lo - twoE_K_lo).hi < 0.0, "Lower cutoff for y(a)=+sin(a) failed")

    # Certify k >= 0.9995 gives e(I) > 4*pi:
    k9995 = IV.frac(1999, 2000)
    K_999 = ellip_F_iv(HALF_PI, IV.pt(k9995.lo), 1200)
    E_999 = ellip_E_iv(HALF_PI, IV.pt(k9995.lo), 1200)
    EmK_999 = ellip_EmK_iv(HALF_PI, IV.pt(k9995.lo), 1200)
    Km2E_lb = IV.pt(K_999.lo) - two * IV.pt(E_999.hi)
    K_over_Km2E_ub = (one - two * IV.pt(E_999.hi) / IV.pt(K_999.lo)).inv()
    ex_999 = eight * Km2E_lb * EmK_999 - four * K_over_Km2E_ub
    check(ex_999.lo > FOUR_PI.hi, f"Theorem A pos k>=0.9995 failed: {ex_999}")

    # Certify compact region [0.85, 0.9995] x [0, pi/2] UNCONDITIONALLY (e(I) > 4*pi):
    k_grid2 = [k_lo_pos.lo, 0.875, 0.90, 0.92, 0.94, 0.96, 0.975, 0.985, 0.993, 0.997, 0.999, k9995.hi]
    p_grid2 = [HALF_PI * IV.pt(float(i)) / IV.pt(20.0) for i in range(21)]
    p_grid2[0] = IV.pt(0.0)
    p_grid2[20] = HALF_PI
    min_ex_pos = ex_999.lo
    for ik in range(len(k_grid2) - 1):
        k1, k2 = IV.pt(k_grid2[ik]), IV.pt(k_grid2[ik + 1])
        EmK1 = ellip_EmK_iv(HALF_PI, k1, 300)
        K2 = ellip_F_iv(HALF_PI, k2, 300)
        twoE_K1 = two * ellip_EFhalf_iv(HALF_PI, k1, 300)
        twoE_K2 = two * ellip_EFhalf_iv(HALF_PI, k2, 300)
        p_star1 = iv_asin((two.sqrt() * k1).inv())
        for ip in range(20):
            pa, pb = p_grid2[ip], p_grid2[ip + 1]
            sa, sb = iv_sin(pa), iv_sin(pb)
            ca, cb = iv_cos(pa), iv_cos(pb)
            if pa.lo <= p_star1.hi and p_star1.lo <= pb.hi:
                ef_ub = ellip_EFhalf_iv(p_star1, k1, 100).hi
                sdn_hi = (two * k1).inv().hi
            else:
                ef_ub = max(ellip_EFhalf_iv(pa, k1, 100).hi, ellip_EFhalf_iv(pb, k1, 100).hi)
                sdn_a = sa * (one - k1.sqr() * sa.sqr()).sqrt()
                sdn_b = sb * (one - k1.sqr() * sb.sqr()).sqrt()
                sdn_hi = max(sdn_a.hi, sdn_b.hi)
            if ef_ub - twoE_K2.lo <= 0.0:
                continue  # impossible (num <= 0)!
            ef_lb = min(ellip_EFhalf_iv(pa, k2, 100).lo, ellip_EFhalf_iv(pb, k2, 100).lo)
            num_iv = IV.pt(ef_lb) - twoE_K1
            num_hi = IV.pt(ef_ub) - twoE_K2
            # c1(t) = 2k(1+t)/(1-k^2+k^2*t^2) is quasiconcave on [0, 1], so its min on [pa, pb] is at an endpoint.
            c1_a = two * k1 * (one + ca) / (one - k1.sqr() + k1.sqr() * ca.sqr())
            c1_b = two * k1 * (one + cb) / (one - k1.sqr() + k1.sqr() * cb.sqr())
            c1_lo = min(c1_a.lo, c1_b.lo)
            # Upper bound on c from y-equation: if c_hi < c1_lo, box is impossible (x(m) < -1)!
            if pa.lo > 0.0:
                sdn_a = sa * (one - k2.sqr() * sa.sqr()).sqrt()
                sdn_b = sb * (one - k2.sqr() * sb.sqr()).sqrt()
                sdn_lo = min(sdn_a.lo, sdn_b.lo)
                c2_hi = (two * num_hi / (k1 * IV.pt(sdn_lo))).hi
                if c2_hi < c1_lo:
                    continue  # impossible (x(m) < -1)!
            c2_lo = (two * num_iv / (k2 * IV.pt(sdn_hi))).lo if num_iv.lo > 0.0 else 0.0
            c_lb = IV.pt(max(c1_lo, c2_lo))
            F0_lo = ellip_F_iv(pa, k1, 100).lo
            EmK0_hi = ellip_EmK_iv(pb, k2, 100).hi
            L_ub = four * (two * K2 - IV.pt(F0_lo)) / c_lb
            ex = four * c_lb * (two * EmK1 - IV.pt(EmK0_hi)) - L_ub
            check(ex.lo > FOUR_PI.hi, f"Theorem A pos N=1 box [{k1},{k2}]x[{pa},{pb}] failed: {ex}")
            min_ex_pos = min(min_ex_pos, ex.lo)

    # 3d) Symmetric y(a) = +sin(alpha) > 0, N >= 2 (requires k > k8 > 0.90):
    # For all N >= 2: e(I) >= 2 * (6*c*(E - (1-k^2)*K) - 8*K/c), with c >= max(4*k, 6*(K - 2E))!
    # Check [0.90, 0.9995] on subintervals, and [0.9995, 1) using c >= 6*(K - 2E)!
    k_grid3 = [k09.lo, 0.94, 0.97, 0.99, 0.998, k9995.hi]
    min_ex_pos_N2 = 1e9
    for ik in range(len(k_grid3) - 1):
        k1, k2 = IV.pt(k_grid3[ik]), IV.pt(k_grid3[ik + 1])
        EmK1 = ellip_EmK_iv(HALF_PI, k1, 400)
        K2 = ellip_F_iv(HALF_PI, k2, 400)
        c_lb = four * k1
        ex_N2 = two * (IV.pt(6.0) * c_lb * EmK1 - eight * K2 / c_lb)
        check(ex_N2.lo > FOUR_PI.hi, f"Theorem A pos N>=2 [{k1},{k2}] failed: {ex_N2}")
        min_ex_pos_N2 = min(min_ex_pos_N2, ex_N2.lo)
    # On [0.9995, 1): c >= 6*(K - 2E) => e(I) >= 2*(36*(K-2E)*EmK - (4/3)*K/(K-2E))
    ex_N2_tail = two * (IV.pt(36.0) * Km2E_lb * EmK_999 - IV.frac(4, 3) * K_over_Km2E_ub)
    check(ex_N2_tail.lo > FOUR_PI.hi, f"Theorem A pos N>=2 k>=0.9995 failed: {ex_N2_tail}")
    min_ex_pos_N2 = min(min_ex_pos_N2, ex_N2_tail.lo)

    print(f"[PASS] Excursions with lambda > 1, incl. (I3): certified unconditionally e(I) >= {fmt_lo(min_ex_neg, 4)} > 4*pi (y(a)=-sin a), "
          f"e(I) >= {fmt_lo(min_ex_pos, 4)} > 4*pi (y(a)=+sin a, N=1), "
          f"e(I) >= {fmt_lo(min_ex_pos_N2, 4)} > 4*pi (y(a)=+sin a, N>=2), "
          f"and figure-8 e(I) >= {fmt_lo(ex_fig8.lo, 4)} > 4*pi.")


if __name__ == "__main__":
    certify_no_reversals()
    certify_theorem_B()
    certify_theorem_A()
    print("\nALL INTERVAL-ARITHMETIC CERTIFICATES PASSED WITH ZERO ERRORS!")
