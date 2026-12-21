"""Exact Adversarial Computational Test for Track 1:
Williams' Algorithmic Method on TC^0 (MAJ o MAJ CAPP & C-Avoid).

Tests:
1. Exact GF(2) Algebraic Normal Form (ANF) degree of MAJ_n (n=3,5,7,9) vs MOD_2.
2. Exact Walsh-Fourier energy captured by degree <= d real polynomials for MAJ_n
   (showing the slow decay of L2 approximation error vs. Chen-Williams' 1/poly(n) CAPP need).
3. Exact CAPP ground truth and GF(2) ANF degree for a disjoint MAJ_3 o MAJ_3 circuit (n=9).
4. Exact finite C-Avoid[k, m] (Range Avoidance) test on a small MAJ-based generator.

NOTE: Finite experiments do NOT prove NEXP != TC^0 or P != NP («لم أثبت المسألة»).
"""
import math
from itertools import product

def anf_degree(truth_table, n):
    """Exact Mobius transform over GF(2) to compute ANF degree."""
    N = 1 << n
    a = list(truth_table)
    for i in range(n):
        bit = 1 << i
        for mask in range(N):
            if mask & bit:
                a[mask] ^= a[mask ^ bit]
    max_deg = 0
    for mask in range(N):
        if a[mask]:
            d = mask.bit_count()
            if d > max_deg:
                max_deg = d
    return max_deg

def walsh_energy_by_degree(truth_table, n):
    """Exact Walsh-Fourier transform on {-1, +1} values to compute L2 energy by degree."""
    N = 1 << n
    # map 0 -> +1, 1 -> -1
    f = [1.0 if b == 0 else -1.0 for b in truth_table]
    for i in range(n):
        bit = 1 << i
        for mask in range(N):
            if (mask & bit) == 0:
                u, v = f[mask], f[mask | bit]
                f[mask] = u + v
                f[mask | bit] = u - v
    energy = {}
    for mask in range(N):
        d = mask.bit_count()
        coeff = f[mask] / N
        energy[d] = energy.get(d, 0.0) + coeff * coeff
    return energy

def maj_tt(n, bias=0):
    """Truth table of threshold gate: 1 iff sum(x) >= ceil(n/2) + bias."""
    thresh = (n + 1) // 2 + bias
    tt = []
    for mask in range(1 << n):
        tt.append(1 if mask.bit_count() >= thresh else 0)
    return tt

def mod2_tt(n):
    return [mask.bit_count() & 1 for mask in range(1 << n)]

def test_maj_vs_mod2():
    print("=== 1. Exact GF(2) ANF Degree: MAJ_n vs MOD_2 ===")
    for n in (3, 5, 7, 9):
        tt_m = maj_tt(n)
        tt_p = mod2_tt(n)
        dm = anf_degree(tt_m, n)
        dp = anf_degree(tt_p, n)
        print(f"n={n}: ANF_deg(MOD_2)={dp}, ANF_deg(MAJ_n)={dm} (Lucas/binomial peak = {1 << (n.bit_length()-1)})")

    print("\n=== 2. Exact Walsh-Fourier L2 Error of Real Degree <= d Approximations to MAJ_n ===")
    for n in (5, 7, 9):
        tt_m = maj_tt(n)
        en = walsh_energy_by_degree(tt_m, n)
        cum = 0.0
        parts = []
        for d in (1, 3, 5):
            if d <= n:
                cum = sum(v for k, v in en.items() if k <= d)
                l2_err = math.sqrt(max(0.0, 1.0 - cum))
                parts.append(f"d<={d}: E={cum:.4f}, L2_err={l2_err:.4f}")
        print(f"n={n}: " + " | ".join(parts))

def test_maj_o_maj():
    print("\n=== 3. Exact Depth-2 Circuit: MAJ_3 o MAJ_3 on n=9 variables ===")
    # 3 disjoint MAJ_3 gates feeding a top MAJ_3 gate (balanced vs biased)
    for bias_name, top_bias, bot_bias in [
        ("Balanced MAJ_3 o MAJ_3 (thresh 2,2)", 0, 0),
        ("Biased   THR_3 o MAJ_3 (top>=3, bot>=2)", 1, 0),
        ("Asym     MAJ_3 o THR_3 (top>=2, bot>=3)", 0, 1),
    ]:
        tt = []
        for mask in range(1 << 9):
            g1 = 1 if (mask & 0b111).bit_count() >= 2 + bot_bias else 0
            g2 = 1 if ((mask >> 3) & 0b111).bit_count() >= 2 + bot_bias else 0
            g3 = 1 if ((mask >> 6) & 0b111).bit_count() >= 2 + bot_bias else 0
            out = 1 if (g1 + g2 + g3) >= 2 + top_bias else 0
            tt.append(out)
        deg = anf_degree(tt, 9)
        acc = sum(tt) / len(tt)
        print(f"{bias_name}: exact_accept_prob={acc:.6f} ({sum(tt)}/512), GF(2)_ANF_deg={deg}")

def test_c_avoid():
    print("\n=== 4. Exact Finite C-Avoid[k=6, m=8] for a Small MAJ-Based Generator ===")
    # Generator G: {0,1}^6 -> {0,1}^8 where each output bit is a MAJ_3 of 3 input bits
    taps = [
        (0, 1, 2), (1, 2, 3), (2, 3, 4), (3, 4, 5),
        (4, 5, 0), (5, 0, 1), (0, 2, 4), (1, 3, 5),
    ]
    image = set()
    for x in range(1 << 6):
        out = 0
        for j, (a, b, c) in enumerate(taps):
            s = ((x >> a) & 1) + ((x >> b) & 1) + ((x >> c) & 1)
            if s >= 2:
                out |= (1 << j)
        image.add(out)
    total = 1 << 8
    avoid_count = total - len(image)
    print(f"k=6 -> m=8: |image|={len(image)}/{total} (collisions={64-len(image)}), non-image strings={avoid_count}/{total} ({100*avoid_count/total:.2f}%)")
    print("Random-sampling finds a non-image string w.p. >= 75%, whereas deterministic FP^NP C-Avoid requires eliminating randomness.")

if __name__ == "__main__":
    test_maj_vs_mod2()
    test_maj_o_maj()
    test_c_avoid()
    print("\nALL TESTS COMPLETED (does NOT prove NEXP != TC^0 or P != NP).")
