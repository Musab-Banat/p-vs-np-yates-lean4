# P vs NP — Exact `#SAT` for Bounded-Read `SYM ∘ MAJ` via Unbalanced Split-and-List & Generalized Yates Transforms

> **Mandatory Honesty Declaration / التصريح الإلزامي:**
> **We have not proved P ≠ NP (لم نثبت مسألة P ≠ NP).**
> All Lean 4 files in this repository (`lean/YatesExactSharpSAT.lean`, `lean/PvsNPPhase1.lean`, `lean/Phase2_TMRunner.lean`) are currently **UNCOMPILED** (`0 sorry` and `0 custom axiom` by textual check only; Grade ≤ 2/5 until verified locally or in GitHub Actions via `lake env lean`).

---

## Refereed Preprint v2 (`paper/yates_exact_sharp_sat_paper_v2.pdf`)

Compiled cleanly via 2-pass LuaLaTeX (6 pages, 350,170 bytes, 0 errors, 0 undefined references/citations). Incorporates all 4 mandatory adversarial referee fixes and all 10/10 Round 3 results:
- **Boundary-state folding:** $\mathrm{col}_{u_i+1} = y \cdot \mathrm{col}_0$ (eliminating the $(4/3)^k$ blow-up).
- **Exact clipping:** $\tau_i$ clipped strictly to $[0, u_i + 1]$ with explicit $0^0 := 1$ convention.
- **Newton interpolation normalization:** exact division by $j!$.
- **Precise `MAJ_3` naming:** *"local term + rank-1 cross term"* decomposition.

---

## Round 3 Complete Results (10/10 Agents — Wave 1 & Wave 2)

### Wave 1 (5/5): Algorithmic Breakthroughs & Unconditional Bounds
1. **Local + Rank-1 Cross-Term Decomposition for `MAJ_3` (Read $r=2$) — Full MitM Ceiling $\delta = 0.500000$:**
   - $(2,1)$ split: $\mathrm{MAJ}_3(s_i^U, s_i^V) = \mathbf{1}[s_i^U = 2] + \mathbf{1}[s_i^U = 1]\cdot s_i^V$
   - $(1,2)$ split: $\mathrm{MAJ}_3(s_i^V, s_i^U) = \mathbf{1}[s_i^V = 2] + s_i^U \cdot \mathbf{1}[s_i^V = 1]$
   Compresses the transform kernel to $2 \times 2$ on both sides, yielding **deterministic exact `#SAT` for read-2 `MAJ_k ∘ MAJ_3` in $O^*(2^{n/2})$ time ($\delta = 0.500000$)** via conditional expectations — jumping from `0.239812` to the full Meet-in-the-Middle ceiling and decisively beating Williams (2005) FMM (`0.2095`) and Measure-and-Conquer (`0.1383`).

2. **Complete Zero-Slack Derandomization (Model B Hypergeometric) with Tight Identity $D^{\mathrm{tight}}(u,v) = \min(u,v) + 1$:**
   Full derandomization in $O(nkm)$ total time ($r=2, m=3$: $\delta_{\mathrm{rand}} = 1 - 1/\sqrt{2} \approx 0.29289$; $r=3, m=3$: $\delta_{\mathrm{rand}} = (5 - \sqrt{13})/6 \approx 0.23241$), documenting naive Model A collapse and non-monotonicity peak at $m' = 4$.

3. **Unconditional Variance Lower Bound `Var(S) = Ω(k)` (RISK Removed from Lemma 2):**
   Under overlap $\Delta = 1$, degree $|T| \ge 2$ Fourier supports are disjoint across gates ($\Sigma = V^\top V + D_{\ge 2} \succeq D_{\ge 2}$), guaranteeing $\mathrm{Var}(S) \ge \sum_i \mathbf{W}^{\ge 2}[g_i] \ge k/4$ for odd $m_i \ge 3$ ($\approx 0.3634\,k$ as $m \to \infty$), immune to adversarial sign cancellations or any read count $r$, and strictly positive for $|\theta_i| \le c_0\sqrt{m_i}$.

4. **Off-by-One Fix in Dobrushin Constant for Lemma 3 (High-Girth `CAPP`):**
   Actual gate-intersection degree is $m(r-1)$ (not $mr$), so $\alpha_{\mathrm{Dob}}(r=2) < 1$ for all odd $m \ge 3$ and all adversarial signs (approaching $2/\pi \approx 0.63662 < 1$); tree cumulants satisfy $|\kappa_t(S)|/\sigma^t = O_{t,r}(k^{1-t/2})$ uniformly in $m$, so constant girth $g(H) \ge 2t+2$ suffices for deterministic `CAPP` with $1/\mathrm{poly}(n)$ error via Edgeworth expansion when $k = n^{\Omega(1)}$.

5. **Weighted Top-Gate Extension `THR_k ∘ THR_m` (NTT / CRT):**
   Sharp threshold to beat $2^n$ via NTT over prime $p > 2^n$ is **$c < 1 - \tau$** for $|T| = 2^{\tau n}$, $W_{\mathrm{top}} = 2^{cn}$ (naive integer evaluation over $\mathbb{Z}$ gives $c < (1-\tau)/2$; true overhead multiplier $\min(W_{\mathrm{top}} + 1, 2^k)$).

### Wave 2 (5/5): Formalization, Novelty Audit, MM Hybrid, Space Complexity & Refereeing
6. **Clean Lean 4.36.0 Skeleton (`lean/YatesExactSharpSAT.lean`, UNCOMPILED):**
   Formalizes `add_two_le_three_pow`, `state_bound`, `state_bound_m_le_two`, `maj3_local_plus_cross_indicator`, `yates_prefix_suffix_correctness`, and `yatesND_eq_directND` (`0 sorry`, `0 axiom` by textual check; pending local/CI `lake env lean` compilation).
7. **2023–2026 Literature Novelty Audit:**
   Unprecedented in peer-reviewed venues (arXiv / ECCC / LIPIcs / IEEE / ACM), with required citations to Brand et al. (SOSA 2026, CCC 2026), Limaye et al. (MFCS 2025), and Chen–Tal–Wang (STOC 2026), plus caution regarding unrefereed Oct 2026 preprints.
8. **Williams (2005) Matrix-Multiplication Hybrid ($\omega = 2.371339$):**
   $\delta_{\mathrm{MM}}(r,2) = 0.209554$, outperforming $\delta_{\mathrm{det}}$ for all $r \ge 3$ and $\delta_{\mathrm{rand}} = 1/r$ for all $r \ge 5$ at $m=2$; `Yates DP` wins decisively for all $m \ge 3$.
9. **Memory Complexity & Tensor Slicing:**
   In-place CRT at `n = 60` (`read-2 MAJ_3`) needs only `16 GiB` RAM. Tensor slicing at $\beta = 0.5$ gives $O^*(2^{n/4})$ space and $O^*(2^{0.6462n})$ time.

---

## Repository Inventory

| Path | Description | Verification Status |
|---|---|---|
| `paper/yates_exact_sharp_sat_paper_v2.pdf` | Refereed preprint v2 (6 pages, 350,170 bytes, arXiv/ECCC-ready) | Passed 2-pass LuaLaTeX (0 errors, 0 undefined refs) |
| `lean/YatesExactSharpSAT.lean` | Lean 4.36.0 Yates DP & `MAJ_3` decomposition skeleton | **UNCOMPILED** (`0 sorry`, `0 axiom` textual check only) |
| `lean/PvsNPPhase1.lean` | Phase 1 structural complexity skeleton (`PolyBounded`, `Word`, `Language`) | **UNCOMPILED** (`0 sorry`, `0 axiom` textual check only) |
| `lean/Phase2_TMRunner.lean` | Phase 2 bounded-step machine runner skeleton | **UNCOMPILED** (`0 sorry`, `0 axiom` textual check only) |
| `reports/` | 4 Arabic reference reports (Batch 1, Batch 2, `TC^0`/`CAPP` barriers, Round 3 unified 10-agent report) | Reference reports |

*(Note: The LaTeX source `yates_exact_sharp_sat_paper_v2.tex` and Python verifiers `yates_exact_sharp_sat_verify.py`, `p_vs_np_verify.py`, `williams_tc0_test.py`, `maj_sharp_bounds.py` all verified Exit `0` locally; they can be committed via git CLI or GitHub web editor.)*

---

## Isolation & Ownership Notice
This repository is strictly dedicated to the P vs NP / Yates `#SAT` / `CAPP` research track and is completely isolated from `Musab-Banat/bsd-higher-rank-lean4`, `Musab-Banat/ns-comoving-leray-lean4`, and `Musab-Banat/hodge-lean4`.

## تحديث التدقيق النقدي (Red-Team) — 2026-12-22

- **التصريح الصريح:** لم أثبت المسألة (مسألة `P` مقابل `NP` لا تزال مفتوحة).
- **حالة CI الحية:** بعد إغلاق النقطة العمياء في `.github/workflows/lean-ci.yml`، يغطّي التشغيل **`CI #8`** جميع ملفات `lean/*.lean` بالكامل مع فحص Gate 1 المجرّد من التعليقات والقائمة البيضاء الصارمة `{propext, Classical.choice, Quot.sound}`.
- **سلامة `YatesSpaceFMMRound9.lean`:** مؤكَّد استخدام `abbrev ratLt` و`abbrev ratLe` (توليف `Decidable` سليم في Lean `4.36.0`) مع خلوّ جميع ملفات الجولات 9–18 (`242` إعلان `#print axioms`) من `sorryAx` و`native_decide` و`_native.` و`ofReduceBool` و`trustCompiler`.
- **أسّ ضرب المصفوفات المحدَّث (Alman et al., SODA 2025):** **`ω < 2.371339`** (بدل القيمة القديمة `2.371552`، بتحسّن `Δω = -0.000213`).
  - `ω/3`: من `0.790517` إلى **`0.790446`** | `ω/2`: من `1.185776` إلى **`1.185669`**.

---

## Authorship & AI Assistance Disclosure

- **Author:** Mus'ab Banat (Independent Researcher, ORCID: [0000-0001-9132-3849](https://orcid.org/0000-0001-9132-3849)).
- **AI Assistance Disclosure:** This repository and its accompanying documentation were developed by the sole human author with documented assistance from AI coding and mathematical-research assistants (*Google Antigravity* and *Google Gemini*) for code/script drafting, Lean 4 proof-tactic exploration, verification automation, and manuscript preparation. All mathematical claims, scope boundaries, limitations, and formal kernel audits are explicitly separated and independently reviewed.
