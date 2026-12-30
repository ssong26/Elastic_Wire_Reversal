#!/usr/bin/env python3
"""Interval certificates (I1)-(I5) for the manuscript. Imports verify_proof.py.
Both programs have to be run.
Run: python -B verify_n2_strict.py"""

from verify_proof import (
    IV, PI, HALF_PI, TWO_PI, FOUR_PI,
    check, fmt_lo, fmt_hi, dn_val, up_val,
    iv_sin, iv_cos, iv_asin, iv_acos, iv_cbrt,
    ellip_F_iv, ellip_E_iv, ellip_EmK_iv, ellip_EFhalf_iv,
)


# ==============================================================================
# 1. CERTIFY FREE-LENGTH REVERSAL MINIMIZERS (lambda = -1, M = 0)
# ==============================================================================
def certify_optimal_reversal() -> tuple[IV, IV]:
    one = IV.pt(1.0)
    two = IV.pt(2.0)
    four = IV.pt(4.0)

    def eval_G_L_A(k_iv: IV, N: int = 300) -> tuple[IV, IV, IV]:
        """Evaluate G(k) = dy - sin(alpha), L_rev(k), and A(k) = E_rev - L_rev on k_iv subset [0.5, 1/sqrt(2))."""
        k2 = k_iv.sqr()
        denom = one - two * k2
        c = (two / denom).sqrt()
        F_force = one / denom
        cos_a = two * denom
        s2 = one - cos_a.sqr()
        sin_a = IV(max(0.0, s2.lo), s2.hi).sqrt()
        cos_p0 = (c * k_iv).inv()
        cos_p0 = IV(max(0.0, cos_p0.lo), min(1.0, cos_p0.hi))
        p0 = iv_acos(cos_p0)

        K = ellip_F_iv(HALF_PI, k_iv, N)
        EmK = ellip_EmK_iv(HALF_PI, k_iv, N)
        EF = ellip_EFhalf_iv(HALF_PI, k_iv, N)
        F0 = ellip_F_iv(p0, k_iv, N)
        EmK0 = ellip_EmK_iv(p0, k_iv, N)
        EF0 = ellip_EFhalf_iv(p0, k_iv, N)

        dy = (four / c) * (EF + EF0)
        G = dy - sin_a
        L_rev = (four / c) * (K + F0)
        # Exact identity E + L = F*(y(L) - y(0)) = 2*F*sin(a) = 4*tan(a) => A = E - L = 4*tan(a) - 2*L!
        A = four * (sin_a / cos_a) - two * L_rev
        return G, L_rev, A

    # 1a) Certify G(k) > 0 on [0.5, 0.65695] (exact rational 13139/20000) via adaptive subdivision:
    k_lo_cut = IV.frac(13139, 20000)
    k_hi_cut = IV.frac(13141, 20000)
    k706 = IV.frac(353, 500)
    stack = [IV(0.5, 0.6565), IV(0.6565, k_lo_cut.hi)]
    while stack:
        k_iv = stack.pop()
        N_pts = 2000 if (k_iv.hi - k_iv.lo) < 0.0006 else 150
        G, _, _ = eval_G_L_A(k_iv, N_pts)
        if G.lo > 0.0:
            continue
        check(k_iv.hi - k_iv.lo > 1e-6, f"G(k) > 0 failed on {k_iv}: {G}")
        mid = 0.5 * (k_iv.lo + k_iv.hi)
        stack.append(IV(k_iv.lo, mid))
        stack.append(IV(mid, k_iv.hi))

    # 1b) Certify G(k) < 0 on [0.65705, 0.706] via adaptive subdivision:
    stack = [IV(k_hi_cut.lo, 0.6575), IV(0.6575, k706.hi)]
    while stack:
        k_iv = stack.pop()
        N_pts = 2000 if (k_iv.hi - k_iv.lo) < 0.0006 else 150
        G, _, _ = eval_G_L_A(k_iv, N_pts)
        if G.hi < 0.0:
            continue
        check(k_iv.hi - k_iv.lo > 1e-6, f"G(k) < 0 failed on {k_iv}: {G}")
        mid = 0.5 * (k_iv.lo + k_iv.hi)
        stack.append(IV(k_iv.lo, mid))
        stack.append(IV(mid, k_iv.hi))

    # On [0.706, 1/sqrt(2)): c >= sqrt(2/(1-2*k706^2)), EF + EF0 <= 2*(E(k706)-0.5*K(k706)), sin_a >= sin_a(k706):
    k706_lo = IV.pt(k706.lo)
    c_tail = (two / (one - two * k706_lo.sqr())).sqrt()
    ef_tail_ub = two * ellip_EFhalf_iv(HALF_PI, k706_lo, 200)
    dy_tail_ub = (four / c_tail) * ef_tail_ub
    sin_a_tail_lb = (one - (two * (one - two * k706_lo.sqr())).sqr()).sqrt()
    check((dy_tail_ub - sin_a_tail_lb).hi < 0.0, "Tail G < 0 failed on [0.706, 1/sqrt(2))")

    # 1c) Enclose L* and 2A on certified zero-bracket k* in [0.65695, 0.65705]:
    twoA_lo, twoA_hi = 1e9, -1e9
    twoL_lo, twoL_hi = 1e9, -1e9
    G_lo_all, G_hi_all = 1e9, -1e9
    found_zero = False
    span = k_hi_cut.hi - k_lo_cut.lo
    for i in range(10):
        ka = k_lo_cut.lo if i == 0 else k_lo_cut.lo + span * i / 10.0
        kb = k_hi_cut.hi if i == 9 else k_lo_cut.lo + span * (i + 1) / 10.0
        k_sub = IV(ka, kb)
        G_s, L_s, A_s = eval_G_L_A(k_sub, 2500)
        G_lo_all = min(G_lo_all, G_s.lo)
        G_hi_all = max(G_hi_all, G_s.hi)
        if G_s.lo <= 0.0 <= G_s.hi:
            found_zero = True
            twoA_lo = min(twoA_lo, (two * A_s).lo)
            twoA_hi = max(twoA_hi, (two * A_s).hi)
            twoL_lo = min(twoL_lo, (two * L_s).lo)
            twoL_hi = max(twoL_hi, (two * L_s).hi)
    check(found_zero and G_lo_all < 0.0 < G_hi_all, "No zero-containing subinterval found in [0.65695, 0.65705]")
    twoA = IV(twoA_lo, twoA_hi)
    twoL = IV(twoL_lo, twoL_hi)

    # 1d) Certify N >= 2 free-length reversals all have 2*A_N > 6*pi >= 2A (non-circular exclusion):
    k_inv_s2 = two.sqrt().inv()
    ef_s2 = ellip_EFhalf_iv(HALF_PI, IV.pt(k_inv_s2.hi), 400)
    c_N2_min = IV.pt(12.0) * ef_s2
    EmK_657 = ellip_EmK_iv(HALF_PI, IV.pt(k_lo_cut.lo), 400)
    K_s2 = ellip_F_iv(HALF_PI, IV.pt(k_inv_s2.hi), 400)
    A_N2_lb = IV.pt(12.0) * (c_N2_min * EmK_657 - IV.frac(4, 3) * K_s2 / c_N2_min)
    check((two * A_N2_lb).lo > (IV.pt(6.0) * PI).hi, f"N>=2 reversal bound failed: 2*A_N2 >= {two * A_N2_lb} vs 6*pi")
    check((two * A_N2_lb).lo > twoA.hi, f"N>=2 reversal bound failed: 2*A_N2 >= {two * A_N2_lb} vs 2A <= {twoA.hi}")

    d_test = IV.frac(23, 200)  # d = 0.115 exact
    d_nbhd_lo = IV.frac(1143, 10000)  # 0.1143 exact
    d_nbhd_hi = IV.frac(579, 5000)    # 0.1158 exact
    L1_test = TWO_PI + d_test
    L1_nbhd_hi = TWO_PI + d_nbhd_hi
    L2_nbhd_lo = FOUR_PI + d_nbhd_lo
    check(twoL.lo > L1_test.hi, f"2*L* not > 2*pi + 0.115: {twoL} vs {L1_test}")
    check(twoL.lo > L1_nbhd_hi.hi, f"2*L* not > 2*pi + 0.1158: {twoL} vs {L1_nbhd_hi}")
    check(L2_nbhd_lo.lo > twoL.hi, f"4*pi + 0.1143 not > 2*L*: {L2_nbhd_lo} vs {twoL}")

    # Check C_2(0.115) > 2A, C_2(0.1158) > 2A (C_2 is decreasing in d), and C_1(0.115) > 2A:
    C2_test = FOUR_PI - two * d_test + (TWO_PI - d_test).sqr() / (FOUR_PI + d_test)
    C2_nbhd_hi = FOUR_PI - two * d_nbhd_hi + (TWO_PI - d_nbhd_hi).sqr() / (FOUR_PI + d_nbhd_hi)
    C1_test = FOUR_PI - two * d_test + (TWO_PI - d_test).sqr() / (TWO_PI + d_test)
    check(C2_test.lo > twoA.hi, f"C2(0.115) not > 2A: {C2_test} vs {twoA}")
    check(C2_nbhd_hi.lo > twoA.hi, f"C2(0.1158) not > 2A: {C2_nbhd_hi} vs {twoA}")
    check(C1_test.lo > twoA.hi, f"C1(0.115) not > 2A: {C1_test} vs {twoA}")

    print(f"[PASS] Optimal reversal: certified k* in [0.65695, 0.65705], 2A in [{fmt_lo(twoA.lo, 5)}, {fmt_hi(twoA.hi, 5)}], "
          f"2*L* in [{fmt_lo(twoL.lo, 5)}, {fmt_hi(twoL.hi, 5)}] > 2*pi+0.1158 ({fmt_hi(L1_nbhd_hi.hi, 5)}), "
          f"N>=2 reversals have 2*A_N >= {fmt_lo((two*A_N2_lb).lo, 2)} > 6*pi >= 2A, "
          f"C2(0.115) >= {fmt_lo(C2_test.lo, 5)} > 2A, C2(0.1158) >= {fmt_lo(C2_nbhd_hi.lo, 5)} > 2A, "
          f"C1(0.115) >= {fmt_lo(C1_test.lo, 5)} > 2A.")
    return twoA, twoL


# ==============================================================================
# 2. CERTIFY lambda > 1 WAVELIKE EXCURSIONS HAVE e(I) > twoA_hi >= 2A
# ==============================================================================
def certify_lam_gt1_above_2A(twoA_hi: float) -> None:
    one = IV.pt(1.0)
    two = IV.pt(2.0)
    four = IV.pt(4.0)
    eight = IV.pt(8.0)
    target = up_val(twoA_hi, 10)

    # 2a) Figure-8: k8 > 0.908 (certify 2E(0.908) - K(0.908) > 0)
    k0908 = IV.frac(227, 250)
    check((two * ellip_EFhalf_iv(HALF_PI, IV.pt(k0908.hi), 600)).lo > 0.0, "Figure-8 k8 > 0.908 check failed")
    k0908_lo = IV.pt(k0908.lo)
    K_0908 = ellip_F_iv(HALF_PI, k0908_lo, 600)
    ex_fig8 = K_0908 * (IV.pt(16.0) * k0908_lo * (two * k0908_lo.sqr() - one) - two / k0908_lo)
    check(ex_fig8.lo > target, f"Figure-8 bound not > {target}: {ex_fig8}")

    # 2b) Symmetric y(a) = -sin(alpha) < 0 on (1/sqrt(2), 0.942] via adaptive subdivision:
    k0_start = two.sqrt().inv().lo
    k_cut = IV.frac(471, 500)
    k_grid = [k0_start + (k_cut.hi - k0_start) * i / 12.0 for i in range(13)]
    k_grid[12] = k_cut.hi
    p_grid = [HALF_PI * IV.pt(float(i)) / IV.pt(12.0) for i in range(13)]
    p_grid[0] = IV.pt(0.0)
    p_grid[12] = HALF_PI
    min_neg = 1e9
    stack_neg = [(IV.pt(k_grid[ik]), IV.pt(k_grid[ik + 1]), p_grid[ip], p_grid[ip + 1])
                 for ik in range(12) for ip in range(12)]
    while stack_neg:
        k1, k2, pa, pb = stack_neg.pop()
        EmK1 = ellip_EmK_iv(HALF_PI, k1, 200)
        K2 = ellip_F_iv(HALF_PI, k2, 200)
        twoE_K1 = two * ellip_EFhalf_iv(HALF_PI, k1, 200)
        twoE_K2 = two * ellip_EFhalf_iv(HALF_PI, k2, 200)
        c_lam = (two / (two * k2.sqr() - one)).sqrt()
        inv_s2k1 = (two.sqrt() * k1).inv()
        p_star1 = iv_asin(IV(min(1.0, inv_s2k1.lo), min(1.0, inv_s2k1.hi)))
        ca, cb = iv_cos(pa), iv_cos(pb)
        sa, sb = iv_sin(pa), iv_sin(pb)
        if pa.lo <= p_star1.hi and p_star1.lo <= pb.hi:
            ef_ub = ellip_EFhalf_iv(p_star1, k1, 100).hi
            sdn_hi = (two * k1).inv().hi
        else:
            ef_ub = max(ellip_EFhalf_iv(pa, k1, 100).hi, ellip_EFhalf_iv(pb, k1, 100).hi)
            sdn_a = sa * (one - k1.sqr() * sa.sqr()).sqrt()
            sdn_b = sb * (one - k1.sqr() * sb.sqr()).sqrt()
            sdn_hi = max(sdn_a.hi, sdn_b.hi)
        if twoE_K1.hi + ef_ub <= 0.0:
            continue
        c1_a = two * k1 * (one + ca) / (one - k1.sqr() + k1.sqr() * ca.sqr())
        c1_b = two * k1 * (one + cb) / (one - k1.sqr() + k1.sqr() * cb.sqr())
        c1_lo = min(c1_a.lo, c1_b.lo)
        ef_lo = min(ellip_EFhalf_iv(pa, k2, 100).lo, ellip_EFhalf_iv(pb, k2, 100).lo)
        num_iv = twoE_K2 + IV.pt(ef_lo)
        c2_lo = (two * num_iv / (k2 * IV.pt(sdn_hi))).lo if num_iv.lo > 0.0 else 0.0
        c_lb = IV.pt(max(c_lam.lo, c1_lo, c2_lo))
        EmK_pa = ellip_EmK_iv(pa, k1, 100)
        F_pa = ellip_F_iv(pa, k2, 100)
        outer_lo = max(0.0, (four * c_lb * EmK_pa - four * F_pa / c_lb).lo)
        ex = eight * c_lb * EmK1 - eight * K2 / c_lb + IV.pt(outer_lo)
        if ex.lo > target:
            min_neg = min(min_neg, ex.lo)
            continue
        dk = k2.lo - k1.lo
        dp = pb.lo - pa.lo
        check(max(dk, dp) > 1e-4, f"lam>1 neg box [{k1},{k2}]x[{pa},{pb}] failed: {ex}")
        if dk * 5.0 >= dp:
            km = IV.pt(0.5 * (k1.lo + k2.lo))
            stack_neg.append((k1, km, pa, pb))
            stack_neg.append((km, k2, pa, pb))
        else:
            pm = IV.pt(0.5 * (pa.lo + pb.hi))
            stack_neg.append((k1, k2, pa, pm))
            stack_neg.append((k1, k2, pm, pb))

    # 2c) Symmetric y(a) = +sin(alpha) > 0, N = 1 on [0.85, 0.9997] and tail [0.9997, 1):
    k085 = IV.frac(17, 20)
    k9997 = IV.frac(9997, 10000)
    K_9997 = ellip_F_iv(HALF_PI, IV.pt(k9997.lo), 1500)
    E_9997 = ellip_E_iv(HALF_PI, IV.pt(k9997.lo), 1500)
    EmK_9997 = ellip_EmK_iv(HALF_PI, IV.pt(k9997.lo), 1500)
    Km2E_lb = IV.pt(K_9997.lo) - two * IV.pt(E_9997.hi)
    K_over_Km2E_ub = (one - two * IV.pt(E_9997.hi) / IV.pt(K_9997.lo)).inv()
    ex_tail = eight * Km2E_lb * EmK_9997 - four * K_over_Km2E_ub
    check(ex_tail.lo > target, f"lam>1 pos tail failed: {ex_tail}")

    k_grid2 = [k085.lo, 0.875, 0.90, 0.92, 0.94, 0.96, 0.975, 0.985, 0.993, 0.997, 0.999, 0.9995, k9997.hi]
    p_grid2 = [HALF_PI * IV.pt(float(i)) / IV.pt(16.0) for i in range(17)]
    p_grid2[0] = IV.pt(0.0)
    p_grid2[16] = HALF_PI
    min_pos = ex_tail.lo
    stack_pos = [(IV.pt(k_grid2[ik]), IV.pt(k_grid2[ik + 1]), p_grid2[ip], p_grid2[ip + 1])
                 for ik in range(len(k_grid2) - 1) for ip in range(16)]
    while stack_pos:
        k1, k2, pa, pb = stack_pos.pop()
        EmK1 = ellip_EmK_iv(HALF_PI, k1, 200)
        K2 = ellip_F_iv(HALF_PI, k2, 200)
        twoE_K1 = two * ellip_EFhalf_iv(HALF_PI, k1, 200)
        twoE_K2 = two * ellip_EFhalf_iv(HALF_PI, k2, 200)
        p_star1 = iv_asin((two.sqrt() * k1).inv())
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
            continue
        ef_lb = min(ellip_EFhalf_iv(pa, k2, 100).lo, ellip_EFhalf_iv(pb, k2, 100).lo)
        num_iv = IV.pt(ef_lb) - twoE_K1
        num_hi = IV.pt(ef_ub) - twoE_K2
        c1_a = two * k1 * (one + ca) / (one - k1.sqr() + k1.sqr() * ca.sqr())
        c1_b = two * k1 * (one + cb) / (one - k1.sqr() + k1.sqr() * cb.sqr())
        c1_lo = min(c1_a.lo, c1_b.lo)
        if pa.lo > 0.0:
            sdn_a = sa * (one - k2.sqr() * sa.sqr()).sqrt()
            sdn_b = sb * (one - k2.sqr() * sb.sqr()).sqrt()
            sdn_lo = min(sdn_a.lo, sdn_b.lo)
            c2_hi = (two * num_hi / (k1 * IV.pt(sdn_lo))).hi
            if c2_hi < c1_lo:
                continue
        c2_lo = (two * num_iv / (k2 * IV.pt(sdn_hi))).lo if num_iv.lo > 0.0 else 0.0
        c_lb = IV.pt(max(c1_lo, c2_lo))
        F0_lo = ellip_F_iv(pa, k1, 100).lo
        EmK0_hi = ellip_EmK_iv(pb, k2, 100).hi
        L_ub = four * (two * K2 - IV.pt(F0_lo)) / c_lb
        ex = four * c_lb * (two * EmK1 - IV.pt(EmK0_hi)) - L_ub
        if ex.lo > target:
            min_pos = min(min_pos, ex.lo)
            continue
        dk = k2.lo - k1.lo
        dp = pb.lo - pa.lo
        check(max(dk, dp) > 1e-4, f"lam>1 pos box [{k1},{k2}]x[{pa},{pb}] failed: {ex}")
        if dk * 5.0 >= dp:
            km = IV.pt(0.5 * (k1.lo + k2.lo))
            stack_pos.append((k1, km, pa, pb))
            stack_pos.append((km, k2, pa, pb))
        else:
            pm = IV.pt(0.5 * (pa.lo + pb.hi))
            stack_pos.append((k1, k2, pa, pm))
            stack_pos.append((k1, k2, pm, pb))

    print(f"[PASS] lambda > 1 wavelike > 2A: certified figure-8 >= {fmt_lo(ex_fig8.lo, 4)}, "
          f"y(a)<0 >= {fmt_lo(min_neg, 4)}, y(a)>0 (N=1) >= {fmt_lo(min_pos, 4)} "
          f"(all > {fmt_hi(twoA_hi, 5)} >= 2A; N>=2 is (I3), certified by verify_proof.py).")


def ellip_FmE_iv(phi: IV, k: IV, N: int = 80) -> IV:
    """Certified enclosure of F(phi,k) - E(phi,k) = k^2 * int_0^phi sin^2(t)/dn(t) dt.
    Integrand is nonnegative and nondecreasing in t, phi, and k."""
    if phi.hi == 0.0:
        return IV.pt(0.0)
    one = IV.pt(1.0)
    N_iv = IV.pt(float(N))
    # Lower bound at (phi.lo, k.lo) via left Riemann sum
    lo_sum = IV.pt(0.0)
    if phi.lo > 0.0:
        d_lo = IV.pt(phi.lo) / N_iv
        k2_lo = IV.pt(k.lo).sqr()
        for i in range(N):
            t0 = IV.pt(phi.lo) * IV.pt(float(i)) / N_iv
            s0 = iv_sin(t0).sqr()
            lo_sum = lo_sum + d_lo * k2_lo * s0 / (one - k2_lo * s0).sqrt()
    # Upper bound at (phi.hi, k.hi) via right Riemann sum
    d_hi = IV.pt(phi.hi) / N_iv
    hi_sum = IV.pt(0.0)
    k2_hi = IV.pt(k.hi).sqr()
    for i in range(N):
        t1 = IV.pt(phi.hi) * IV.pt(float(i + 1)) / N_iv
        t1 = IV(t1.lo, min(t1.hi, HALF_PI.hi))
        s1 = iv_sin(t1).sqr()
        hi_sum = hi_sum + d_hi * k2_hi * s1 / (one - k2_hi * s1).sqrt()
    return IV(lo_sum.lo, hi_sum.hi)


# ==============================================================================
# 3. CERTIFY lambda <= 1 DIMPLE BOUND: e(I) > twoA_hi OR e(I)/d(I)^(1/3) > 31.6
# ==============================================================================
def certify_lam_le1_dimple_bound(twoA_hi: float) -> None:
    """
    For every wavelike symmetric excursion with lam <= 1 (so k in (0, 0.777]),
    k0 = c*k*cos(phi0) >= 1, and d(I) > 0:
      either e(I) > twoA_hi >= 2A, OR e(I) / d(I)^(1/3) > 31.6
    (and 31.6 * 0.115^(1/3) >= 15.3669 > twoA_hi >= 2A).
    """
    one = IV.pt(1.0)
    two = IV.pt(2.0)
    four = IV.pt(4.0)
    # Certify against the rationalized printed upper bound (N4, V3-A) and check [0.1143, 0.1158] left endpoint (N1):
    target_e_str = fmt_hi(up_val(twoA_hi, 10), 5)
    target_e_printed = IV.frac(int(target_e_str.replace(".", "")), 100000)
    target_e = max(up_val(twoA_hi, 10), target_e_printed.hi)
    d_test = IV.frac(23, 200)
    d_nbhd_lo = IV.frac(1143, 10000)
    c3_thresh = IV.frac(158, 5)  # exact 31.6
    check((c3_thresh * iv_cbrt(d_test)).lo > target_e, "31.6 * 0.115^(1/3) <= target_e")
    check((c3_thresh * iv_cbrt(d_nbhd_lo)).lo > target_e, "31.6 * 0.1143^(1/3) <= target_e")

    # 3a) Small-k analytic certificate on k in (0, 0.12], N = 1 (32 phi0 cells):
    # Using (1-u)^(-1/2) <= 1 + C_up*u and (1-2u)/sqrt(1-u) >= 1 - C_dn*u on [0, k_s^2],
    # k cancels identically from e(I)/d(I)^(1/3).
    k_s_iv = IV.frac(3, 25)
    k_s = IV.pt(k_s_iv.hi)
    k_s2 = k_s.sqr()
    C_up = (two * (one - k_s2).sqrt() * (one - k_s2)).inv()
    C_dn = IV.pt(1.5) + IV.pt(0.625) * k_s2 / ((one - k_s2).sqr() * (one - k_s2).sqrt())
    p_grid_s = [HALF_PI * IV.pt(float(i)) / IV.pt(32.0) for i in range(33)]
    p_grid_s[0] = IV.pt(0.0)
    p_grid_s[32] = HALF_PI
    min_c3_small = 1e9
    for ip in range(32):
        pa, pb = p_grid_s[ip], p_grid_s[ip + 1]
        S_lo = PI + IV.pt(pa.lo)
        C_rat = (IV.pt(0.5) * (C_up + C_dn)) / (one - IV.pt(0.5) * C_dn * k_s2)
        sa, sb = iv_sin(pa), iv_sin(pb)
        ca, cb = iv_cos(pa), iv_cos(pb)
        s_iv = IV(sa.lo, sb.hi)
        sin2_lo = two * IV.pt(sa.lo) * IV.pt(cb.lo)
        bracket_ub = (C_rat - IV.frac(2, 3) * s_iv.sqr()).hi
        check(bracket_ub > 0.0, f"Small-k bracket_ub <= 0 on box {ip}")
        denom_ub = iv_cbrt(four * IV.pt(sb.hi).sqr().sqr() * (C_rat - IV.frac(2, 3) * IV.pt(sa.lo).sqr()))
        num_lb = two * (one - IV.pt(0.5) * C_dn * k_s2) * S_lo * (S_lo + IV.pt(0.5) * sin2_lo) - four * (one + C_rat * k_s2) * IV.pt(sb.hi).sqr()
        c3_lb = (num_lb / denom_ub).lo
        check(c3_lb > c3_thresh.hi, f"Small-k box {ip} [{pa},{pb}] failed: c3_lb = {c3_lb}")
        min_c3_small = min(min_c3_small, c3_lb)

    # 3b) Compact region k in [0.12, 0.777], N = 1: certify EITHER e(I) > target_e OR e(I)/d(I)^(1/3) > 31.6!
    k_cap = IV.frac(777, 1000)
    k_grid_mid = [k_s_iv.lo + (0.45 - k_s_iv.lo) * i / 16.0 for i in range(17)] + [0.45 + (k_cap.hi - 0.45) * i / 10.0 for i in range(1, 11)]
    k_grid_mid[-1] = k_cap.hi
    p_grid_mid = [HALF_PI * IV.pt(float(i)) / IV.pt(24.0) for i in range(25)]
    p_grid_mid[0] = IV.pt(0.0)
    p_grid_mid[24] = HALF_PI
    min_c3_mid = min_c3_small
    min_e_high = 1e9
    cache_k = {}
    cache_p = {}

    def get_k_ellip(k_iv: IV, N_pts: int):
        key = (k_iv.lo, N_pts)
        val = cache_k.get(key)
        if val is None:
            EmK = ellip_EmK_iv(HALF_PI, k_iv, N_pts)
            K = ellip_F_iv(HALF_PI, k_iv, N_pts)
            twoE_K = two * ellip_EFhalf_iv(HALF_PI, k_iv, N_pts)
            KmE = ellip_FmE_iv(HALF_PI, k_iv, N_pts)
            val = (EmK, K, twoE_K, KmE)
            cache_k[key] = val
        return val

    def get_p_ellip(kind: str, p_iv: IV, k_iv: IV, N_pts: int) -> IV:
        key = (kind, p_iv.lo, p_iv.hi, k_iv.lo, N_pts)
        val = cache_p.get(key)
        if val is None:
            if kind == "EF":
                val = ellip_EFhalf_iv(p_iv, k_iv, N_pts)
            elif kind == "EmK":
                val = ellip_EmK_iv(p_iv, k_iv, N_pts)
            elif kind == "F":
                val = ellip_F_iv(p_iv, k_iv, N_pts)
            else:
                val = ellip_FmE_iv(p_iv, k_iv, N_pts)
            cache_p[key] = val
        return val

    stack_mid = [(IV.pt(k_grid_mid[ik]), IV.pt(k_grid_mid[ik + 1]), p_grid_mid[ip], p_grid_mid[ip + 1])
                 for ik in range(len(k_grid_mid) - 1) for ip in range(24)]
    while stack_mid:
        k1, k2, pa, pb = stack_mid.pop()
        dk = k2.lo - k1.lo
        dp = pb.lo - pa.lo
        passed = False
        ex_lb = 0.0
        d_over_k3_ub = 0.0
        c3_lb = 0.0
        # Fast coarse pass first; try finer Riemann sum only if box is already narrow.
        n_schedule = [(50, 30), (140, 90)] if max(dk, dp) < 0.035 else [(50, 30)]
        for N_big, N_sm in n_schedule:
            EmK1, _, twoE_K1, _ = get_k_ellip(k1, N_big)
            _, K2, twoE_K2, KmE2 = get_k_ellip(k2, N_big)
            inv_s2k1 = (two.sqrt() * k1).inv()
            p_star1 = iv_asin(IV(min(1.0, inv_s2k1.lo), min(1.0, inv_s2k1.hi))) if inv_s2k1.lo < 1.0 else HALF_PI
            sa, sb = iv_sin(pa), iv_sin(pb)
            ca, cb = iv_cos(pa), iv_cos(pb)
            if pa.lo <= p_star1.hi and p_star1.lo <= pb.hi:
                sdn_hi = (two * k1).inv().hi
            else:
                sdn_hi = max((sa * (one - k1.sqr() * sa.sqr()).sqrt()).hi,
                             (sb * (one - k1.sqr() * sb.sqr()).sqrt()).hi)
            ef_lo = min(get_p_ellip("EF", pa, k2, N_sm).lo, get_p_ellip("EF", pb, k2, N_sm).lo)
            num_lo = twoE_K2 + IV.pt(ef_lo)
            c_lb = two * num_lo / (k2 * IV.pt(sdn_hi))
            c_k0_lo = (k2 * IV.pt(ca.hi)).inv().lo if ca.hi > 0.0 else 0.0
            c_lb = IV.pt(max(c_lb.lo, c_k0_lo))

            if pa.lo > 0.0:
                if pa.lo <= p_star1.hi and p_star1.lo <= pb.hi:
                    ef_hi = get_p_ellip("EF", p_star1, k1, N_sm).hi
                else:
                    ef_hi = max(get_p_ellip("EF", pa, k1, N_sm).hi, get_p_ellip("EF", pb, k1, N_sm).hi)
                sdn_lo = min((sa * (one - k2.sqr() * sa.sqr()).sqrt()).lo,
                             (sb * (one - k2.sqr() * sb.sqr()).sqrt()).lo)
                c_ub = two * (twoE_K1 + IV.pt(ef_hi)) / (k1 * IV.pt(sdn_lo))
                if (c_ub * k2 * IV.pt(ca.hi)).hi < 1.0:
                    passed = True
                    break

            EmK0_iv = get_p_ellip("EmK", pa, k1, N_sm)
            F0_hi = get_p_ellip("F", pb, k2, N_sm).hi
            L_ub = four * (two * K2 + IV.pt(F0_hi)) / c_lb
            ex_lb = (four * c_lb * (two * EmK1 + IV.pt(EmK0_iv.lo)) - L_ub).lo
            if ex_lb > target_e:
                min_e_high = min(min_e_high, ex_lb)
                passed = True
                break
            # Exact k-cancelled lower bound on e(I)/d(I)^(1/3):
            # e(I)/k = 8*num/(sin*dn)*(2*J + J0) - 4*sin*dn*(2K+F0)/(2*num), where J = EmK/k^2 is increasing in k.
            # d(I)/k^3 <= 4*sin*(dn*(4*H + 2*H0)/(2*num) - (2/3)*sin^2), where H = (F-E)/k^2 is increasing in k.
            J1 = EmK1 / k1.sqr()
            J0_lo = EmK0_iv / k1.sqr()
            H2 = KmE2 / k2.sqr()
            H0_hi = get_p_ellip("FmE", pb, k2, N_sm) / k2.sqr()
            e_over_k_lb = (IV.pt(8.0) * num_lo * (two * J1 + IV.pt(J0_lo.lo)) / IV.pt(sdn_hi)
                           - four * IV.pt(sdn_hi) * (two * K2 + IV.pt(F0_hi)) / (two * num_lo)).lo
            dn_hi = (one - k1.sqr() * sa.sqr()).sqrt()
            # Exact: 1 - dn0 = k^2*s^2/(1+dn0) >= k^2*s^2/(1+dn_hi), and (asin(x)-x)/x^3 >= 1/6 + (3/40)*x^2.
            sub_coeff_lo = (one + dn_hi).inv() + IV.frac(1, 6) + IV.frac(3, 40) * k1.sqr() * sa.sqr()
            d_over_k3_ub = (four * sb * (dn_hi * (four * H2 + two * IV.pt(H0_hi.hi)) / (two * num_lo)
                                         - sub_coeff_lo * sa.sqr())).hi
            if d_over_k3_ub <= 0.0:
                passed = True
                break
            c3_lb = (IV.pt(e_over_k_lb) / iv_cbrt(IV.pt(d_over_k3_ub))).lo
            if c3_lb > c3_thresh.hi:
                min_c3_mid = min(min_c3_mid, c3_lb)
                passed = True
                break
        if passed:
            continue
        check(max(dk, dp) > 1e-4, f"lam<=1 box [{k1},{k2}]x[{pa},{pb}] failed: ex_lb={ex_lb:.4f}, d_over_k3_ub={d_over_k3_ub:.5f}, c3_lb={c3_lb:.4f}")
        if dk * 5.0 >= dp:
            km = IV.pt(0.5 * (k1.lo + k2.lo))
            stack_mid.append((k1, km, pa, pb))
            stack_mid.append((km, k2, pa, pb))
        else:
            pm = IV.pt(0.5 * (pa.lo + pb.hi))
            stack_mid.append((k1, k2, pa, pm))
            stack_mid.append((k1, k2, pm, pb))

    # 3c) N >= 2 for lam <= 1:
    # For N >= 2 and k in (0, 0.42]: E0 - 0.5*F0 >= 0 (since k < 1/sqrt(2)), and comparing the prefix
    # weighted average of the decreasing function 1 - 2k^2 sin^2(phi) (weight 1/dn) with the full average
    # gives (2E-K)*F0 <= 2*K*(E0-0.5*F0), hence (2NK+F0)/(N*(2E-K)+(E0-0.5*F0)) <= 2K/(2E-K), so:
    #   c_N >= 4*(2E-K)/(k*sin(phi0)),  E_N >= 16*c_N*EmK >= 64*(2E-K)*k*J(k)/sin(phi0),
    #   L_N <= 4*k*sin(phi0)*K/(2E-K),  d_N <= 4*k*sin(phi0)*2(K-E)/(2E-K) = 8*k^3*sin(phi0)*H(k)/(2E-K).
    # Hence e_N/d_N^(1/3) >= (64*(2E-K)*J(k) - 4*K/(2E-K)) / (8*H(k)/(2E-K))^(1/3) > 31.6!
    k_n2_iv = IV.frac(21, 50)
    k_n2_hi = IV.pt(k_n2_iv.hi)
    twoE_K_42 = two * ellip_EFhalf_iv(HALF_PI, k_n2_hi, 300)
    K_42 = ellip_F_iv(HALF_PI, k_n2_hi, 300)
    J_0 = PI / four  # J(k) = int_0^{pi/2} cos^2(t)/dn(t) dt >= int_0^{pi/2} cos^2(t) dt = pi/4
    H_42 = ellip_FmE_iv(HALF_PI, k_n2_hi, 300) / k_n2_hi.sqr()
    c3_N2_small = ((IV.pt(64.0) * twoE_K_42 * J_0 - four * K_42 / twoE_K_42)
                   / iv_cbrt(IV.pt(8.0) * H_42 / twoE_K_42)).lo
    check(c3_N2_small > c3_thresh.hi, f"lam<=1 N>=2 (0, 0.42] failed: {c3_N2_small}")
    # On [0.42, 0.777], N >= 2 gives c_N >= 8*(2E-K)/sin_max and E_N/L_N > 3 (Theorem B) => e_N > (32/3)*c_N*EmK > target_e.
    min_N2 = 1e9
    for k1f, k2f in [(k_n2_iv.lo, 0.50), (0.50, 0.60), (0.60, k_cap.hi)]:
        k1, k2 = IV.pt(k1f), IV.pt(k2f)
        EmK1 = ellip_EmK_iv(HALF_PI, k1, 300)
        twoE_K2 = two * ellip_EFhalf_iv(HALF_PI, k2, 300)
        sin_ub = two * k2 * (one - k2.sqr()).sqrt() if (two * k2.sqr()).hi <= 1.0 else one
        c_N2 = IV.pt(8.0) * twoE_K2 / sin_ub  # since N >= 2 => 4*N >= 8
        e_N2 = IV.frac(32, 3) * c_N2 * EmK1
        check(e_N2.lo > target_e, f"lam<=1 N>=2 [{k1f},{k2f}] failed: {e_N2}")
        min_N2 = min(min_N2, e_N2.lo)

    print(f"[PASS] lambda <= 1 dimple bound: certified on (0, 0.777] either e(I) > {target_e_str} "
          f"(min above cutoff = {fmt_lo(min_e_high, 4)}) or e(I)/d(I)^(1/3) >= {fmt_lo(min_c3_mid, 4)} > 31.6 "
          f"(so 31.6*0.115^(1/3) >= {fmt_lo((c3_thresh * iv_cbrt(d_test)).lo, 5)} > {target_e_str}; "
          f"N >= 2: c3 >= {fmt_lo(c3_N2_small, 2)} on (0, 0.42], e(I) >= {fmt_lo(min_N2, 4)} on [0.42, 0.777]).")


if __name__ == "__main__":
    twoA, twoL = certify_optimal_reversal()
    certify_lam_gt1_above_2A(twoA.hi)
    certify_lam_le1_dimple_bound(twoA.hi)
    print("\nALL n=2 STRICT DOUBLE-REVERSAL CERTIFICATES PASSED WITH ZERO ERRORS!")
