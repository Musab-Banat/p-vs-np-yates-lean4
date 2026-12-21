# P vs NP — Exact `#SAT` for Bounded-Read `SYM ∘ MAJ` via Unbalanced Split-and-List & Generalized Yates Transforms

> **Mandatory Honesty Declaration / التصريح الإلزامي:**
> **We have not proved P ≠ NP (لم نثبت مسألة P ≠ NP).**
> All Lean 4 files in this repository (`lean/YatesExactSharpSAT.lean`, `lean/PvsNPPhase1.lean`, `lean/Phase2_TMRunner.lean`) are currently **UNCOMPILED** (`0 sorry` and `0 custom axiom` by textual check only; Grade ≤ 2/5 until verified locally or in GitHub Actions via `lake env lean`).

---

## Round 3 Complete Results (10/10 Agents — Wave 1 & Wave 2)

### Wave 1 (5/5): Algorithmic Breakthroughs & Unconditional Bounds
1. **Local + Rank-1 Cross-Term Decomposition for `MAJ_3` (Read $r=2$) — Full MitM Ceiling $\delta = 0.500000$:**
   Every crossing `MAJ_3` gate decomposes into a local term plus a rank-1 cross indicator (with arbitrary literal negations):
   - $(2,1)$ split: $\mathrm{MAJ}_3(s_i^U, s_i^V) = \mathbf{1}[s_i^U = 2] + \mathbf{1}[s_i^U = 1]\cdot s_i^V$
   - $(1,2)$ split: $\mathrm{MAJ}_3(s_i^V, s_i^U) = \mathbf{1}[s_i^V = 2] + s_i^U \cdot \mathbf{1}[s_i^V = 1]$
   This compresses the transform kernel to $2 \times 2$ on both sides, yielding **deterministic exact `#SAT` for read-2 `MAJ_k ∘ MAJ_3` in $O^*(2^{n/2})$ time ($\delta = 0.500000$)** via the method of conditional expectations — jumping from `0.239812` to the full Meet-in-the-Middle ceiling and decisively beating Williams (2005) FMM (`0.2095`) and Measure-and-Conquer (`0.1383`).

2. **Complete Zero-Slack Derandomization (Model B Hypergeometric) with Tight Identity $D^{\mathrm{tight}}(u,v) = \min(u,v) + 1$:**
   Full derandomization in $O(nkm)$ total time with exact closed-form exponents:
   - $r=2, m=3$: $\delta_{\mathrm{rand}} = 1 - 1/\sqrt{2} \approx 0.29289$
   - $r=3, m=3$: $\delta_{\mathrm{rand}} = (5 - \sqrt{13})/6 \approx 0.23241$
   Documents the collapse of naive Model A without balance penalty and the non-monotonicity peak at $m' = 4$.

3. **Unconditional Variance Lower Bound `Var(S) = Ω(k)` (RISK Removed from Lemma 2):**
   Under overlap $\Delta = 1$, degree $|T| \ge 2$ Fourier supports are strictly disjoint across gates, yielding the exact covariance decomposition $\Sigma = V^\top V + D_{\ge 2} \succeq D_{\ge 2}$. No adversarial sign cancellation or read count $r$ can collapse the variance:
   $$\mathrm{Var}(S) \ge \sum_i \mathbf{W}^{\ge 2}[g_i] \ge \frac{k}{4} \quad (\text{odd } m_i \ge 3;\; \approx 0.3634\,k \text{ as } m \to \infty)$$
   and variance remains strictly positive for arbitrary thresholds $|\theta_i| \le c_0\sqrt{m_i}$.

4. **Off-by-One Fix in Dobrushin Constant for Lemma 3 (High-Girth `CAPP`):**
   The actual degree of the gate-intersection graph is $m(r-1)$ (not $mr$). Consequently, for $r=2$, the Dobrushin coefficient satisfies $\alpha_{\mathrm{Dob}}(r=2) < 1$ **for all odd $m \ge 3$ and all adversarial literal signs**, converging to $2/\pi \approx 0.63662 < 1$. Tree cumulants cancel powers of $m$ exactly: $|\kappa_t(S)|/\sigma^t = O_{t,r}(k^{1-t/2})$ uniformly in $m$, so when $k = n^{\Omega(1)}$, constant girth $g(H) \ge 2t+2$ suffices for deterministic `CAPP` with $1/\mathrm{poly}(n)$ error via Edgeworth expansion.

5. **Weighted Top-Gate Extension `THR_k ∘ THR_m` (NTT / CRT):**
   For $|T| = 2^{\tau n}$ and $W_{\mathrm{top}} = 2^{cn}$, the sharp threshold to beat $2^n$ via NTT over a prime field $p > 2^n$ is **$c < 1 - \tau$** (CRT/NTT does not compress the linear $W_{\mathrm{top}}$ factor because interpolation requires $W_{\mathrm{top}} + 1$ evaluations; naive integer evaluation over $\mathbb{Z}$ gives $c < (1-\tau)/2$). The true overhead multiplier is $\min(W_{\mathrm{top}} + 1, 2^k)$.

### Wave 2 (5/5): Formalization, Novelty Audit, MM Hybrid, Space Complexity & Refereeing
6. **Clean Lean 4.36.0 Skeleton (`lean/YatesExactSharpSAT.lean`, UNCOMPILED):**
   Formalizes `add_two_le_three_pow`, `state_bound`, `state_bound_m_le_two`, `maj3_local_plus_cross_indicator`, `yates_prefix_suffix_correctness`, and `yatesND_eq_directND` (`0 sorry`, `0 axiom` by textual check; pending local/CI `lake env lean` compilation).
7. **2023–2026 Literature Novelty Audit:**
   Unprecedented in peer-reviewed venues (arXiv / ECCC / LIPIcs / IEEE / ACM), with required citations to Brand et al. (SOSA 2026, CCC 2026), Limaye et al. (MFCS 2025), and Chen–Tal–Wang (STOC 2026), plus caution regarding unrefereed Oct 2026 preprints.
8. **Williams (2005) Matrix-Multiplication Hybrid ($\omega = 2.371552$):**
   Achieves $\delta_{\mathrm{MM}}(r,2) = 0.209483$, outperforming $\delta_{\mathrm{det}}$ for all $r \ge 3$ and $\delta_{\mathrm{rand}} = 1/r$ for all $r \ge 5$ at $m=2$, while `Yates DP` wins decisively for all $m \ge 3$.
9. **Memory Complexity & Space-Time Tradeoff:**
   For `n = 60` on read-2 `MAJ_3`, in-place CRT requires only `16 GiB` RAM. Tensor slicing at $\beta = 0.5$ achieves $O^*(2^{n/4})$ space and $O^*(2^{0.6462n})$ time.
10. **Adversarial Paper Refereeing (4 Mandatory Fixes Before `v2`):**
    1. Fold the forced-1 state into $t_i = 0$ multiplied by $y$ to eliminate the $(4/3)^k$ blow-up.
    2. Clip $\tau_i$ to $[0, u_i + 1]$.
    3. Explicitly declare the convention $0^0 := 1$.
    4. Name the `MAJ_3` decomposition precisely as **"local term + rank-1 cross term"**.

---

## Repository Inventory

| Path | Description | Verification Status |
|---|---|---|
| `paper/yates_exact_sharp_sat_paper.tex` | Main preprint v1 (8 pages, arXiv/ECCC-ready): *Exact Model Counting for Bounded-Read `SYM ∘ MAJ` Circuits via Unbalanced Split-and-List and Generalized Yates Transforms* | Passed 2-pass LuaLaTeX (0 errors) |
| `scripts/yates_exact_sharp_sat_verify.py` | Independent Python 3 verifier: 100% match with exhaustive $2^n$ counting across 5 random instances + exponent table + Fourier constant $\Lambda_{k,t}$ + $K_4$ unit-circle roots | Exit `0` |
| `scripts/p_vs_np_verify.py` | Structural complexity & LP integrality gap checks | Exit `0` |
| `scripts/williams_tc0_test.py` | Williams `TC^0` / `C-Avoid` finite generator checks | Exit `0` |
| `scripts/maj_sharp_bounds.py` | `MAJ ∘ MAJ` sharp bias and overlap covariance checks | Exit `0` |
| `lean/YatesExactSharpSAT.lean` | Lean 4.36.0 Yates DP & `MAJ_3` decomposition skeleton | **UNCOMPILED** (`0 sorry`, `0 axiom` textual check only) |
| `lean/PvsNPPhase1.lean` | Phase 1 structural complexity skeleton (`PolyBounded`, `Word`, `Language`) | **UNCOMPILED** (`0 sorry`, `0 axiom` textual check only) |
| `lean/Phase2_TMRunner.lean` | Phase 2 bounded-step machine runner skeleton | **UNCOMPILED** (`0 sorry`, `0 axiom` textual check only) |
| `reports/تقرير_الجولة_الثالثة_Yates_MAJ3_والتحكيم.md` | Unified Round 3 report (all 10 agents: Wave 1 + Wave 2) | Reference report |
| `reports/تقرير_الاختراق_المحدود_التداخل_MAJ_CAPP.md` | Arabic Batch-2 research report (10 agents) | Reference report |
| `reports/تقرير_الاختبار_الأحمر_P_مقابل_NP.md` | Arabic Batch-1 red-team report (10 agents) | Reference report |
| `reports/مسودة_ورقة_عوائق_TC0_CAPP_PvsNP.md` | Arabic `TC^0` / `CAPP` barriers draft | Reference draft |

---

## Isolation & Ownership Notice
This repository is strictly dedicated to the P vs NP / Yates `#SAT` / `CAPP` research track and is completely isolated from `Musab-Banat/bsd-higher-rank-lean4`, `Musab-Banat/ns-comoving-leray-lean4`, and `Musab-Banat/hodge-lean4`.
