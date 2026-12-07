# Exact Determination of $\lambda^*_q(d, 1) = c_q(d, 0)$ for All Prime Powers $q \ge 7$ (Leaving Only $\{3, 4, 5\}$ Open)

[![Verification CI](https://github.com/lluiseriksson/affine-subspace-exact-q7/actions/workflows/verify.yml/badge.svg)](https://github.com/lluiseriksson/affine-subspace-exact-q7/actions/workflows/verify.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Complete machine-verified artifacts for **AIRR.SCIENCE `ARR-2026-15RDBS4NMR8XE9M1`** by **Lluis Eriksson** (Independent Researcher, Östersund, Sweden, 2026):

> **Sub-Unit Translation Spectral Gaps via $2$D Column-Profile Cauchy--Schwarz, Additive-Energy and $3$-Bucket Coset Stability Beyond $\frac{1}{4}$, Exact Determination $\lambda^*_q(d, 1) = c_q(d, 0)$ for All Prime Powers $q \ge 7$ (Leaving Only $\{3, 4, 5\}$ Open), and Sharpened Zero-Exception Universal $\frac{1}{9 q^2}$ Breaking Across All $q \ge 3, d \ge 2$**

## Main Results

1. **Theorem 1(A) — Sub-Unit Translation Spectral Gap (Breaking the $\frac{1}{4}$ Generic Spectral Wall):**
   For prime $p \in \{5, 7\}$, any nonempty $A \subseteq \F_p^n$, and any $v \in \F_p^n \setminus \{0\}$, fibering $\F_p^n$ into vertical $v$-lines and $2$-planes containing $v$ and combining the prime-$p$ single-$p$-cycle column constraints $\max(0, 2 a_i - p) \le g_i \le a_i - 1$ with an exact $2$D Cauchy--Schwarz and pairwise-intersection column floor proves
   $$p_{\mathrm{tr}}(v)\bigl(1 - p_{\mathrm{tr}}(v)\bigr) \le C_p \cdot \frac{|B|}{|A|^2}, \qquad C_7 = \frac{3}{5}, \quad C_5 = \frac{2}{3},$$
   exhaustively kernel-certified over all $3{,}432$ column profiles of $\F_7^2$ and all $252$ profiles of $\F_5^2$. Thus $W := \{v \in \F_p^n : p_{\mathrm{tr}}(v) \ge r_+(C_p \eta_0)\}$ is an exact $\F_p$-vector subspace up to $\eta_0 < \frac{10}{27}$ ($p = 7$) and $\eta_0 < \frac{1}{3}$ ($p = 5$).
2. **Theorem 1(B) — Global Finite-$n$ Stability Beyond $\frac{1}{4}$ (Zero $p^{-n}$ Error):**
   Combining $2$-line midpoint additive energy ($|W|/|A| \ge \sum w_i^2 \ge \sigma_0$), exact finite-$n$ wrong-codimension elimination for $\mathrm{codim}(W) \neq d$, and a $3$-bucket coset balance quadratic $\frac{2 p}{p - 1} s^2 - 2 s + \eta_0 \ge 0$ lifts global finite-$n$ stability past $\frac{1}{4}$ to **$\eta_0 = \frac{3}{10} = 0.300$** ($p = 7$) and **$\eta_0 = \frac{7}{25} = 0.280$** ($p = 5$) across all $d \ge 1$.
3. **Theorem 2 — Exact Determination $\lambda^*_q(d, 1) = c_q(d, 0)$ for ALL Prime Powers $q \ge 7$:**
   Single-piece PZ-weighted concave quadratic duals at $\eta_0 = \frac{3}{10}$ settle $q = 7$ across **every** $d \ge 2$ ($1.090\times$ at $d = 2$, $1.110\times$ for all $d \ge 3$), settling **45 of 48** prime powers in $[3, 151]$ and **all prime powers $q \ge 7$**, leaving **only $3$ prime powers open in all of mathematics**: $\{3, 4, 5\}$.
4. **Theorem 3 — Frontier Surge on $q = 5$ ($+40\%$) & Upgraded Zero-Exception Universal Breaking:**
   - **ALL $q \ge 3$ and ALL $d \ge 2$ (zero exceptions):** $\lambda^*_q(d, 1) \le 1 - \frac{1}{q} - \frac{1}{9 q^2}$ (upgraded from $\frac{1}{12 q^2}$!)
   - **ALL $q \ge 3$ and ALL $d \ge 3$ (zero exceptions):** $\lambda^*_q(d, 1) \le 1 - \frac{1}{q} - \frac{1}{6 q^2}$
   - **ALL $q \ge 5$:** $\frac{7}{20 q^2}$ ($d \ge 2$, $+40\%$) and $\frac{5}{12 q^2}$ ($d \ge 3$, $+39\%$)
   - **ALL $q \ge 7$:** **EXACT** $\lambda^*_q(d, 1) = c_q(d, 0)$ for all $d \ge 2$.

## Verification & Reproducibility

### 1. Zero-Dependency Lean 4.31.0 Formalization (0 Mathlib, 0 `sorry`, 0 `Classical.choice`, 0 Hardcoded Tables)
```bash
cd Lean4
lake build
lake env lean AuditAxioms.lean
```
All **20** audited theorems in `FiniteFieldAffineStatsQ7.MainTheorems` compile with **0 errors, 0 warnings, 0 `sorry`, and 0 uses of `Classical.choice`** (9 theorems with zero axioms and 11 with `[propext, Quot.sound]` only). Both the exhaustive 2D column-profile verifiers (`252` profiles for $p = 5$ and `3,432` profiles for $p = 7$) and all non-line drop profiles `dropC50` are computed directly inside the Lean 4 kernel.

### 2. Dual AST-Audited Zero-Float Python Verifiers (Stdlib Only)
```bash
python3 verify_zero_float.py
python3 verify_independent.py
```
Both scripts self-audit their ASTs to enforce zero float literals, zero `float()` calls, and stdlib-only imports.

### 3. Figure & Manuscript
```bash
python3 generate_figures.py
pdflatex paper.tex && pdflatex paper.tex && pdflatex paper.tex
```

## License
MIT License — see [LICENSE](LICENSE).
