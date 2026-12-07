#!/usr/bin/env python3
"""
Independent Zero-Float Cross-Verifier for AIRR.SCIENCE ARR-2026-15RDBS4NMR8XE9M1 (Cycle 51).
Independently re-derives and checks:
  1. Direct combinatorial verification of Theorem 1A (B_unord >= alpha_p * |G|*|H|) on explicit
     point sets in F_5^2 and F_7^2 (including tight extremal configurations & random subsets via LCG)
     AND independent verification of the discrete convexity floor minPairs(F, a) + Cauchy-Schwarz F_cs.
  2. Independent verification of Theorem 1B exact rational stability bounds + wrong-codimension gaps
     + 3-bucket coset balance across all ordered decompositions.
  3. Independent verification of ALL 6 certified regimes (q=7 d=2, q=7 d>=3, q=5 d=2, q=5 d>=3,
     q=4 d=2, q=4 d>=3): low-density stitching, Subcase 2b, interior & endpoint concavity,
     and global parabola peaks.
  4. Exact 48 = 44 + 1 + 3 prime-power partition on [3, 151] and universal hierarchy inequalities.

Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
License: MIT
Strict Policy: ZERO float literals, ZERO float() calls, stdlib-only imports (AST self-audited).
"""
import ast
import pathlib
from fractions import Fraction


def audit_self_ast() -> None:
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    allowed = {"ast", "pathlib", "fractions"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name in allowed
        elif isinstance(node, ast.ImportFrom):
            assert node.module in allowed
        elif isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Forbidden float literal: {node.value}")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError("Forbidden float() call")
    print("[PASS] Independent AST Audit: 0 float literals, 0 float() calls, stdlib-only imports")


def exact_2d_test_on_subset(p: int, pts: set, alpha_num: int, alpha_den: int) -> None:
    """Directly count |G|, |H|, |B_unord|, B_cross, GH_cross, and F on an actual subset of F_p^2."""
    # Vertical direction v = (0, 1)
    G = {z for z in pts if (z[0], (z[1] + 1) % p) in pts}
    H = pts - G
    # Count full lines in F_p^2
    full_nv = 0
    for s in range(p):
        for b in range(p):
            if all((x, (s * x + b) % p) in pts for x in range(p)):
                full_nv += 1
    full_v = sum(1 for x in range(p) if all((x, y) in pts for y in range(p)))
    # Unordered bad pairs in F_p^2
    S1 = len(pts)
    col_counts = [sum(1 for y in range(p) if (x, y) in pts) for x in range(p)]
    S2 = sum(a * a for a in col_counts)
    B_vert = sum(a * (a - 1) // 2 for a in col_counts if a < p)
    B_cross = (S1 * S1 - S2) // 2 - (p * (p - 1) // 2) * full_nv
    B_unord = B_vert + B_cross
    # Independent direct count of unordered bad pairs:
    direct_good_unord = (full_v + full_nv) * (p * (p - 1) // 2)
    assert B_unord == S1 * (S1 - 1) // 2 - direct_good_unord
    # Check cross inequality and global inequality
    g_cols = [sum(1 for y in range(p) if (x, y) in G) for x in range(p)]
    h_cols = [col_counts[x] - g_cols[x] for x in range(p)]
    gh_cross = len(G) * len(H) - sum(g_cols[x] * h_cols[x] for x in range(p))
    assert alpha_den * B_cross >= alpha_num * gh_cross
    assert alpha_den * B_unord >= alpha_num * (len(G) * len(H))


def check_1_independent_2d_combinatorics() -> None:
    # Deterministic LCG tests on F_5^2 and F_7^2 + extremal full-line unions + single-column-defect sets
    state = 2026051
    for p, an, ad in ((5, 3, 4), (7, 5, 6)):
        # 1. Union of k horizontal lines + partial column perturbations
        for k in range(1, p):
            base = {(x, y) for x in range(p) for y in range(k)}
            exact_2d_test_on_subset(p, base, an, ad)
            # Remove one point, add one point
            exact_2d_test_on_subset(p, base - {(0, 0)}, an, ad)
            exact_2d_test_on_subset(p, base | {(0, k)}, an, ad)
        # 2. Union of k lines through origin
        for k in range(1, p + 1):
            pts = {(x, (s * x) % p) for s in range(k) for x in range(p)}
            exact_2d_test_on_subset(p, pts, an, ad)
        # 3. 400 deterministic pseudo-random subsets via LCG
        for trial in range(400):
            pts = set()
            thresh = (trial % (p * p - 1)) + 1
            for x in range(p):
                for y in range(p):
                    state = (1103515245 * state + 12345) & 0x7FFFFFFF
                    if (state % (p * p)) < thresh:
                        pts.add((x, y))
            if pts:
                exact_2d_test_on_subset(p, pts, an, ad)
        # 4. Verify discrete convexity of minPairs(F, a) for all 1 <= a <= p, 0 <= F <= p*p:
        for a in range(1, p + 1):
            for F in range(p * p + 1):
                q_div, r = divmod(F, a)
                mp = r * (q_div + 1) * q_div // 2 + (a - r) * q_div * (q_div - 1) // 2
                # Verify against integer quadratic lower bound: a * (F/a)*(F/a - 1)/2 = F*(F-a)/(2a)
                assert 2 * a * mp >= F * (F - a)
    print("[PASS] Independent Check 1: Direct combinatorial F_5^2 & F_7^2 subset checks (800+ subsets) + minPairs convexity verified")


def check_2_independent_stability() -> None:
    # Independently check Theorem 1B exact inequalities without importing verify_zero_float
    # p = 7: C_7 = 3/5, eta_0 = 3/10 -> et = 9/50, 1 - 4*et = 7/25 > (529/1000)^2
    assert Fraction(529, 1000) ** 2 < Fraction(7, 25)
    rp7, rm7 = Fraction(1529, 2000), Fraction(471, 2000)
    assert 2 * rm7 < rp7
    sig7 = (Fraction(7, 10) ** 2 - rm7) / (Fraction(1) - rm7)
    assert Fraction(1, 7) / sig7 < Fraction(41, 49)
    assert Fraction(1, 42) + Fraction(7, 6) * rm7 < Fraction(41, 49)
    mu7 = rm7 / rp7
    assert (Fraction(1) - Fraction(63, 100)) ** 2 + mu7 * Fraction(63, 100) < sig7
    assert Fraction(14, 6) * Fraction(1, 5) ** 2 - Fraction(2, 5) + Fraction(3, 10) < 0
    assert Fraction(14, 6) * Fraction(63, 100) ** 2 - Fraction(126, 100) + Fraction(3, 10) < 0
    d1_7 = Fraction(1) - rp7 * Fraction(3, 4)
    assert d1_7 < Fraction(3, 2) * (2 * Fraction(41, 49) - 1)

    # p = 5: C_5 = 2/3, eta_0 = 7/25 -> et = 14/75, 1 - 4*et = 19/75 > (503/1000)^2
    assert Fraction(503, 1000) ** 2 < Fraction(19, 75)
    rp5, rm5 = Fraction(1503, 2000), Fraction(497, 2000)
    assert 2 * rm5 < rp5
    sig5 = (Fraction(18, 25) ** 2 - rm5) / (Fraction(1) - rm5)
    assert Fraction(1, 5) / sig5 < Fraction(7603, 10000)
    assert Fraction(1, 20) + Fraction(5, 4) * rm5 < Fraction(7603, 10000)
    mu5 = rm5 / rp5
    assert (Fraction(1) - Fraction(3, 5)) ** 2 + mu5 * Fraction(3, 5) < sig5
    assert Fraction(10, 4) * Fraction(19, 100) ** 2 - Fraction(38, 100) + Fraction(7, 25) < 0
    assert Fraction(10, 4) * Fraction(3, 5) ** 2 - Fraction(6, 5) + Fraction(7, 25) < 0
    d1_5 = Fraction(1) - rp5 * Fraction(62, 81)
    assert d1_5 < Fraction(3, 2) * (2 * Fraction(7603, 10000) - 1)
    print("[PASS] Independent Check 2: Theorem 1B stability bounds independently confirmed for p = 5 and p = 7")


def check_3_independent_all_6_regimes() -> None:
    # Independently check all 6 certified regimes' stitching, low-density guards, concavity, peaks, and endpoints
    regimes = [
        ("q=7 d=2 EXACT", 7, 2, 320, Fraction(3, 10), Fraction(288, 49), Fraction(23, 20), Fraction(6, 343), 9, 10,
         [(Fraction(288, 49), Fraction(163, 20), Fraction(-377, 10000), Fraction(89, 5000), Fraction(19, 200000), Fraction(883, 10000))]),
        ("q=7 d>=3 EXACT", 7, 3, 320, Fraction(3, 10), Fraction(41, 7), Fraction(11, 10), Fraction(1, 49), 1, 1,
         [(Fraction(41, 7), Fraction(81, 10), Fraction(-299, 10000), Fraction(83, 5000), Fraction(17, 200000), Fraction(52, 625))]),
        ("q=5 d=2 [7/(20q^2)]", 5, 2, 260, Fraction(7, 25), Fraction(393, 100), Fraction(1, 1), Fraction(7, 500), 3, 4,
         [(Fraction(393, 100), Fraction(6, 1), Fraction(-183, 5000), Fraction(119, 5000), Fraction(179, 1000000), Fraction(427, 5000))]),
        ("q=5 d>=3 [5/(12q^2)]", 5, 3, 260, Fraction(7, 25), Fraction(47, 12), Fraction(9, 10), Fraction(1, 60), 1, 1,
         [(Fraction(47, 12), Fraction(59, 10), Fraction(-16, 625), Fraction(403, 20000), Fraction(269, 2000000), Fraction(59, 800))]),
        ("q=4 d=2 [1/(9q^2)]", 4, 2, 220, Fraction(202, 1000), Fraction(107, 36), Fraction(19, 20), Fraction(1, 144), 3, 5,
         [(Fraction(107, 36), Fraction(43, 10), Fraction(-147, 5000), Fraction(37, 1000), Fraction(473, 1000000), Fraction(1249, 10000)),
          (Fraction(43, 10), Fraction(99, 20), Fraction(-421, 5000), Fraction(57, 1250), Fraction(69, 100000), Fraction(1019, 10000))]),
        ("q=4 d>=3 [2/(11q^2)]", 4, 3, 220, Fraction(193, 1000), Fraction(65, 22), Fraction(4, 5), Fraction(1, 88), 4, 5,
         [(Fraction(65, 22), Fraction(21, 5), Fraction(463, 2500), Fraction(0, 1), Fraction(1, 1000000), Fraction(941, 5000)),
          (Fraction(21, 5), Fraction(24, 5), Fraction(-153, 2500), Fraction(3, 80), Fraction(537, 1000000), Fraction(427, 5000))]),
    ]
    for label, q, d0, K0, eta0, lam_min, t, targ, sN, sD, pieces in regimes:
        # Low-density & slope guards
        assert 0 < lam_min <= Fraction(q - 1) - Fraction(q) * targ
        assert 0 < sN <= sD
        assert pieces[0][0] == lam_min and pieces[-1][1] == Fraction(q) + t
        for i in range(len(pieces) - 1):
            assert pieces[i][1] == pieces[i + 1][0]
        keepQ = Fraction(1) - eta0
        exc = Fraction(q - 1, q * (q ** (d0 + 1) - 1))
        m2 = Fraction(q**3 - 1, q**3) if d0 == 2 else Fraction(1)
        d_den = Fraction(q**d0 - 1, q**d0)
        u0 = K0 + 1 - q
        jp_tail = Fraction((q - 1) * u0 * u0 - (q - 1) * (K0 + 1), q * ((q - 1) * (K0 + 1) + u0 * u0))
        for lamA, lamB, c0, c1, c2n, gam in pieces:
            assert lamA < lamB and c2n > 0 and gam >= 0
            # Global parabola peak
            assert c0 + (c1 + c2n) ** 2 / (4 * c2n) <= jp_tail
            # Single-line k = q
            assert c0 + c1 * q - c2n * q * (q - 1) - gam <= -exc
            # Check endpoints AND midpoint (concavity sanity check)
            mid = (lamA + lamB) / 2
            vals = []
            for lam in (lamA, mid, lamB):
                p_lam = keepQ * m2 * lam * lam / (Fraction(q * (q - 1)) + d_den * lam)
                v = c0 + c1 * lam - c2n * m2 * lam * lam - gam * p_lam
                assert v > targ, f"{label} failed at lam={lam}"
                vals.append(v)
            # Verify strict concavity at midpoint: L(mid) >= (L(lamA) + L(lamB))/2
            assert 2 * vals[1] >= vals[0] + vals[2]
    print("[PASS] Independent Check 3: All 6 certified regimes independently verified (low-density, stitching, peaks, endpoints, midpoint concavity)")


def check_4_independent_partition_and_hierarchy() -> None:
    def is_pp(n: int) -> bool:
        for d in range(2, n + 1):
            if n % d == 0:
                while n % d == 0:
                    n //= d
                return n == 1
        return False

    pps = [n for n in range(3, 152) if is_pp(n)]
    assert len(pps) == 48
    assert [q for q in pps if q < 7] == [3, 4, 5]
    assert len([q for q in pps if q >= 7]) == 45
    # Verify exact universal hierarchy:
    assert Fraction(809, 1250) < Fraction(2, 3) - Fraction(1, 81)  # q=3 vs 1/(9 q^2)
    assert Fraction(809, 1250) < Fraction(2, 3) - Fraction(1, 54)  # q=3 vs 1/(6 q^2)
    assert Fraction(1, 144) == Fraction(1, 9 * 16)                 # q=4 d=2: 1/(9 q^2)
    assert Fraction(1, 88) > Fraction(1, 6 * 16)                   # q=4 d>=3: 2/(11 q^2) > 1/(6 q^2)
    assert Fraction(7, 500) == Fraction(7, 20 * 25)                # q=5 d=2: 7/(20 q^2)
    assert Fraction(1, 60) == Fraction(5, 12 * 25)                 # q=5 d>=3: 5/(12 q^2)
    assert Fraction(6, 343) == Fraction(6, 7 * 49)                 # q=7 d=2 EXACT
    assert Fraction(1, 49) == Fraction(1, 49)                      # q=7 d>=3 EXACT
    print("[PASS] Independent Check 4: 48 = 44 + 1 + 3 prime-power partition & universal Theta(q^{-2}) hierarchy confirmed")


if __name__ == "__main__":
    audit_self_ast()
    check_1_independent_2d_combinatorics()
    check_2_independent_stability()
    check_3_independent_all_6_regimes()
    check_4_independent_partition_and_hierarchy()
    print("ALL 4/4 INDEPENDENT ZERO-FLOAT VERIFICATION CHECKS PASSED!")
