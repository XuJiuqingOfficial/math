# RationalNormKummerSieve — Paper & Lean 4 Mechanized Companion

**Author:** Yanze Zhang (Shenzhen University · `LittleTina098@163.com`)  
**Toolchain:** `leanprover/lean4:v4.36.0` · **Dependency:** `mathlib4 @ v4.36.0`  
**Custom Axioms:** `0` · **`sorry` / `admit`:** `0`

This repository hosts the complete LaTeX manuscript (31-page compiled PDF) and the standalone, zero-custom-axiom Lean 4 mechanized companion library for:

> **Yanze Zhang**, ***Rational-Norm Projected Kummer–Selberg Upper-Bound Sieves and Singular-Series Spike Flattening on Pre-Cyclotomic Shifted Primes*** (2026).

### Repository Contents

- **[`paper/main.pdf`](paper/main.pdf)** — Compiled 31-page mathematical journal manuscript (including full paper-analytic proofs in §4, numerical primorial benchmarks, and complete 23-item bibliography).
- **[`paper/main.tex`](paper/main.tex)** & **[`paper/references.bib`](paper/references.bib)** — Self-contained LaTeX2e source and BibTeX bibliography.
- **[`RationalNormKummerSieve/Core.lean`](RationalNormKummerSieve/Core.lean)** & **[`RationalNormKummerSieve.lean`](RationalNormKummerSieve.lean)** — Standalone Lean 4 formalization (1,635 lines, 19 public theorems across 5 layers).
- **[`scripts/AxiomAudit.lean`](scripts/AxiomAudit.lean)** — One-command `#print axioms` audit script verifying that all 19 public theorems depend exclusively on `{propext, Classical.choice, Quot.sound}`.

---

## 1. Transparent Scope & Epistemic Boundary (For Peer Reviewers)

Building directly upon `Mathlib.NumberTheory.SelbergSieve` (contributed to Mathlib by Arend Mellendijk, 2024), this library formalizes the complete discrete, algebraic, combinatorial, and extremal $\Lambda^2$-sieve skeleton underlying rational-norm projected Kummer–Hecke sieving on shifted primes $q = 2kp + 1$ ($m \mid 2k$).

To maintain strict mathematical honesty between **mechanically verified discrete/sieve theorems** and **complex-analytic $L$-function inputs** (which are proved analytically on paper in §4 of [`paper/main.pdf`](paper/main.pdf) because number-field Hecke $L$-function zero-free regions and the rational large sieve are not yet in `Mathlib v4.36.0`), the 19 public theorems are explicitly stratified into five layers:

| Layer | Mathematical Content | Theorem Count | Mechanization Status in Lean 4 |
|---|---|:---:|---|
| **Layer 1** | Extremal closure of `Mathlib.NumberTheory.SelbergSieve`: Möbius inversion of optimal weights `selbergOptWeights`, `mainSum = G(s)⁻¹`, uniform bound `\|w_d\| ≤ 1`, and level-truncated `3^ω(d)` fundamental upper bound | **7** | **100% Unconditional** (zero external hypotheses) |
| **Layer 2** | Local stem-field root-count `{m, 0}` dichotomy for $x^m = a$ in $\mathbb{F}_q$ ($m \mid q-1, a \neq 0$) and pointwise $\{0,1\}$ Kummer character orthogonality over primitive $m$-th roots of unity in $\mathbb{C}$ | **5** | **100% Unconditional** |
| **Layer 3** | Rational-norm Kummer–Selberg exchange theorem: couples pointwise non-negative Kummer character decompositions (with quadratic abelian overlap multiplicity $\delta_2$) with optimal $\Lambda^2$ weights, locking all remainder congruences onto **rational integer moduli** $d \le s.\mathrm{level}$ | **1** | **100% Unconditional** |
| **Layer 4** | Blind-spot-free Heath-Brown Type-I / Type-II factor-list interval dichotomy ($1 \le D, D^3 \le X$), rational-norm distribution exponent balance $\theta_{\mathrm{rat}}(d) = \frac{2}{2d+1}$ beating Galois-closure loss $\varphi(m)$, and uniform $< 2$ flattening of odd-prime singular-series spikes $\prod_{p \in S}\frac{p-1}{p-2}\frac{p-1}{p} < 2$ | **3** | **100% Unconditional** |
| **Layer 5** | End-to-end master closure theorems & $a = 10$ specialization, taking the analytic level-$y$ remainder bound as an explicit `Prop` hypothesis `RationalNormHeckeDispersionSpec` (**zero custom `axiom` declarations**) | **3** | **Conditional on explicit `Prop` parameter** `RationalNormHeckeDispersionSpec` (discharged on paper in §4, Theorem 4.5) |

Every declaration in this repository depends **exclusively** on Lean's three standard foundational axioms: `{propext, Classical.choice, Quot.sound}`.

---

## 2. Quick Verification Guide (Lean 4)

Ensure [`elan`](https://github.com/leanprover/elan) is installed. Clone this repository and run:

```bash
git clone https://github.com/XuJiuqingOfficial/math.git
cd "math/Rational-Norm Projected Kummer–Selberg Sieves"

# 1. Fetch precompiled Mathlib v4.36.0 cache (.olean binaries)
lake exe cache get

# 2. Build the library (0 errors, 0 warnings, 0 sorry)
lake build

# 3. Print foundational axiom dependencies for all 19 public theorems
lake env lean scripts/AxiomAudit.lean
```

To recompile the LaTeX manuscript from source:

```bash
cd paper
pdflatex main.tex && pdflatex main.tex && pdflatex main.tex
```

---

## 3. Paper-to-Lean Correspondence Table

All declarations reside in namespace `RationalNormKummerSieve` (implemented in [`RationalNormKummerSieve/Core.lean`](RationalNormKummerSieve/Core.lean)), aligned verbatim with the theorem numbering in [`paper/main.pdf`](paper/main.pdf):

| Paper Reference | Mathematical Statement | Lean 4 Declaration |
|---|---|---|
| **Proposition 2.1(a)** | Positivity of truncated Selberg gain sum $G(s) \ge 1 > 0$ | `selbergGainSum_ge_one`, `selbergGainSum_pos` |
| **Proposition 2.1(b)** | Normalization $w_1 = 1$, level support, and `IsUpperMoebius` | `selbergOptWeights_one_and_support`, `upperMoebius_lambdaSquared_selbergOptWeights` |
| **Theorem 2.2** | Diagonalized extremal main term $\mathrm{mainSum}(\lambda^{(2)}(w_{\mathrm{opt}})) = G(s)^{-1}$ | `selberg_mainSum_optWeights_eq_inv_gainSum` |
| **Theorem 2.3** | Uniform boundedness of optimal Selberg weights $\|w_d\| \le 1$ | `abs_selbergOptWeights_le_one` |
| **Theorem 2.4** | Level-truncated Selberg sieve bound with $3^{\omega(d)}$ remainder weights | `selberg_sieve_fundamental_level_bound` |
| **Lemma 3.1** | Local `{m, 0}` root-count dichotomy & $1/m$ real projection in $\mathbb{F}_q$ | `stem_field_degree_one_root_dichotomy`, `stem_field_degree_one_root_dichotomy_real` |
| **Lemma 3.2** | Primitive $m$-th root Kummer character orthogonality in $\mathbb{C}$ and $\mathbb{R}$ | `kummer_character_orthogonality_indicator`, `kummer_character_orthogonality_indicator_mul`, `kummer_character_orthogonality_indicator_re` |
| **Theorem 3.3** | Rational-norm Kummer–Selberg exchange upper bound | `kummer_selberg_rational_norm_exchange_bound` |
| **Lemma 4.1** | Heath-Brown blind-spot-free Type-I / Type-II factor interval dichotomy | `heath_brown_typeI_typeII_interval_dichotomy` |
| **Proposition 4.4** | Distribution exponent $\theta_{\mathrm{rat}}(m) = \frac{2}{2m+1}$ & stem multiplier $< 1 < \varphi(m)$ | `rational_norm_distribution_level_and_stem_multiplier` |
| **Theorem 5.1** | Cyclotomic multiplier bound & uniform $< 2$ odd-prime spike flattening | `cyclotomic_hecke_primorial_spike_flattening` |
| **Theorem 5.2** | Master Kummer–Selberg upper bound under `RationalNormHeckeDispersionSpec` | `rational_norm_kummer_sieve_master_theorem` |
| **Corollary 5.3** | Uniform $\frac{3}{2}\delta_2 B_{\mathrm{base}} + E$ bound on smooth-quotient shifted primes | `rational_norm_kummer_sieve_flattening_corollary` |
| **Corollary 5.4** | Specialization to base $a = 10$ ($q \neq 2, 5$) shifted primes | `base_ten_shifted_prime_kummer_sieve_bound` |

---

## 4. 中文审阅说明（Chinese Summary for Reviewers）

本仓库托管 **Yanze Zhang**（深圳大学 / Shenzhen University）关于**《预满足分圆同余移位素数上的有理范数投影 Kummer–Selberg 上界筛与奇异级数尖峰削平》**的完整论文手稿（[`paper/main.pdf`](paper/main.pdf)，31 页，含完整纸面解析证明与 23 篇核验文献）及独立 Lean 4（`v4.36.0` + `Mathlib v4.36.0`）形式化验证伴随库：

- **零自定义公理、零 `sorry`**：Layers 1–4 共 16 条定理 100% 无条件机械验证了从 `Mathlib.NumberTheory.SelbergSieve` 极值闭合（含 $|w_d| \le 1$）、干域局部 `{m, 0}` 根二分、Kummer 特征交换主余分离、Heath-Brown 区间无盲区二分到奇异级数尖峰乘积 $< 2$ 的全部离散与组合筛法核心；
- **清晰解析边界**：Layer 5 共 3 条合龙定理通过显式 `Prop` 参数 `RationalNormHeckeDispersionSpec` 接收复变解析余项界（纸面完整复变解析证明见论文 §4 Theorem 4.5），不引入任何隐藏 `axiom`。

---

## Citation

```bibtex
@misc{Zhang2026RationalNormKummerSieve,
  author       = {Zhang, Yanze},
  title        = {Rational-Norm Projected {Kummer--Selberg} Upper-Bound Sieves and Singular-Series Spike Flattening on Pre-Cyclotomic Shifted Primes},
  year         = {2026},
  note         = {Preprint and Lean 4 mechanized companion (\texttt{v4.36.0} / \texttt{Mathlib v4.36.0}), directory \emph{Rational-Norm Projected Kummer--Selberg Sieves}},
  howpublished = {\url{https://github.com/XuJiuqingOfficial/math}}
}
```

## Acknowledgements & License

Built on [`leanprover-community/mathlib4`](https://github.com/leanprover-community/mathlib4), specifically extending `Mathlib.NumberTheory.SelbergSieve` by Arend Mellendijk (2024). Released under the [Apache-2.0 License](LICENSE).
