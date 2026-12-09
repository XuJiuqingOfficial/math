# ToricCyclicResultantGcd — Paper & Lean 4 Mechanized Companion

**Author:** Yanze Zhang (Shenzhen University · `LittleTina098@163.com`)  
**Toolchain:** `leanprover/lean4:v4.36.0` · **Dependency:** `mathlib4 @ v4.36.0`  
**Custom Axioms:** `0` · **External `Prop` Assumptions:** `0` · **`sorry` / `admit`:** `0`

This repository hosts the complete LaTeX manuscript (26-page compiled PDF) and the standalone, 100% unconditional, zero-custom-axiom Lean 4 mechanized companion library for:

> **Yanze Zhang**, ***Effective Subexponential Greatest Common Divisor Bounds for Moving Exponential Polynomials and Toric Orbits Without the Subspace Theorem*** (2026).

### Repository Contents

- **[`paper/main.pdf`](paper/main.pdf)** — Compiled 26-page mathematical journal manuscript (including full paper proofs of Theorems 1.1–1.4, multi-scale numerical benchmarks, and verified 19-item bibliography).
- **[`paper/main.tex`](paper/main.tex)** & **[`paper/references.bib`](paper/references.bib)** — Self-contained LaTeX2e source and BibTeX bibliography.
- **[`ToricCyclicResultantGcd/Core.lean`](ToricCyclicResultantGcd/Core.lean)** & **[`ToricCyclicResultantGcd.lean`](ToricCyclicResultantGcd.lean)** — Standalone Lean 4 formalization (4,412 lines, 18 public theorems across 5 layers, 100% unconditional).
- **[`scripts/AxiomAudit.lean`](scripts/AxiomAudit.lean)** — One-command `#print axioms` audit script verifying that all 18 public theorems depend exclusively on `{propext, Classical.choice, Quot.sound}`.

---

## 1. Transparent Scope & Epistemic Boundary (For Peer Reviewers)

Classical subexponential upper bounds for greatest common divisors of $S$-unit sums and toric orbits (Bugeaud–Corvaja–Zannier 2003, Corvaja–Zannier 2005, Levin 2019, Grieve–Wang 2021) rely on Schmidt's Subspace Theorem, making the implied constants ineffective and restricting the Hamming weight $w$ to remain fixed; meanwhile, recent Arakelov / arithmetic Bézout approaches (Campagna–Dill 2026) control only multiplicity-free single prime ideals and accumulate exponents along the partial harmonic sum $\sum_{j=2}^w \frac{1}{j} > 1$ for $w \ge 4$.

On the single-rank shared-base slice modulo $a^p - 1$ and non-unit quadratic Lucas sequences $U_p(P_L, Q_L)$, this work replaces both the Subspace Theorem and Minkowski's Second Theorem with a simultaneous modular Dirichlet pigeonhole threshold $B_d(p) = \lfloor p^{d/(d+1)} \rfloor$ coupled to a univariate $D \times D$ $a$-circulant resultant matrix $M_R \in M_{D \times D}(\mathbb{Z})$ ($1 \le D \le B_d(p) < p$). Unlike hybrid formalizations that require conditional analytic hypotheses, **every single theorem in the paper is 100% unconditionally mechanized in Lean 4 (`v4.36.0`)**:

| Layer | Mathematical Content | Theorem Count | Mechanization Status in Lean 4 |
|---|---|:---:|---|
| **Layer 1** | Simultaneous modular Dirichlet approximation threshold $B_d(p) = \lfloor p^{d/(d+1)} \rfloor < p$ (`dirichletBound`) and finite pigeonhole collision without $d^{d/2}$ Hadamard inflation | **3** | **100% Unconditional** (zero external hypotheses) |
| **Layer 2** | $D \times D$ $a$-circulant resultant matrix `cyclicResultantMatrix`: integer adjugate divisibility, unique cyclic-shift permutation $\ell$-adic non-vanishing lock, and fractional-power weighted column-$L^1$ bound | **3** | **100% Unconditional** |
| **Layer 3** | Finite $\ell$-adic valuation-collision carry-merging induction ($v_\ell(a) = 1$) and main effective subexponential GCD theorems: box-supported polynomial-weight sums ($|U| = o(p^{d/(d+1)})$, Theorem 1.2), nonlinear multivariate toric orbits (Theorem 1.3), and moving univariate exponential polynomials ($w(p) = o(\frac{\log p}{\log\log\log p})$ / $c\sqrt{\log p}$, Theorem 1.1) | **6** | **100% Unconditional** |
| **Layer 4** | Sharpness counterexamples (perfect-power base $a = b^e$ and composite exponent $n$) and the quadratic Lucas dichotomy on `QuadRing P_L Q_L`: finite Hensel lifting modulo $\ell^N$ for $|Q_L| \ge 2$ (Theorem 1.4(a)) vs. explicit fixed-height four-term Fibonacci $F_{2p}$ exponential breakdown on $U_p(7,1)$ (Theorem 1.4(b)) | **5** | **100% Unconditional** |
| **Layer 5** | Decimal repunit $R_{10}(p) = (10^p - 1)/9$ specialization bounding arbitrary-weight moving collisions with arbitrary integer coefficients (including $5 \mid c_j$, Corollary 6.1) | **1** | **100% Unconditional** |

Every declaration in this repository depends **exclusively** on Lean's three standard foundational axioms `{propext, Classical.choice, Quot.sound}`. Note explicitly that the infinitude of decimal or generalized repunit primes (the Repunit Prime Conjecture) and effective bounds for two multiplicatively independent bases $\gcd(a^n - 1, b^n - 1)$ remain open problems.

---

## 2. Quick Verification Guide (Lean 4)

Ensure [`elan`](https://github.com/leanprover/elan) is installed. Clone this repository and run:

```bash
git clone https://github.com/XuJiuqingOfficial/math.git
cd "math/Effective Subexponential Toric and Exponential-Polynomial GCD Bounds"

# 1. Fetch precompiled Mathlib v4.36.0 cache (.olean binaries)
lake exe cache get

# 2. Build the library (0 errors, 0 warnings, 0 sorry)
lake build

# 3. Print foundational axiom dependencies for all 18 public theorems
lake env lean scripts/AxiomAudit.lean
```

To recompile the LaTeX manuscript from source:

```bash
cd paper
pdflatex main.tex && pdflatex main.tex && pdflatex main.tex
```

---

## 3. Paper-to-Lean Correspondence Table

All declarations reside in namespace `ToricCyclicResultantGcd` (implemented in [`ToricCyclicResultantGcd/Core.lean`](ToricCyclicResultantGcd/Core.lean)), aligned verbatim with the theorem numbering in [`paper/main.pdf`](paper/main.pdf):

| Paper Reference | Mathematical Statement | Lean 4 Declaration |
|---|---|---|
| **Lemma 2.1(a)–(b)** | Arithmetic specification $B_d^{d+1} \le p^d < (B_d+1)^{d+1}$ and $1 \le B_d < p$ | `dirichletBound_spec` |
| **Lemma 2.1(c)** | Real fractional-power upper bound $B_d(p) \le p^{d/(d+1)}$ | `dirichletBound_le_rpow` |
| **Proposition 2.2** | Simultaneous modular Dirichlet approximation ($1 \le D \le B_d$, $\|E_i\| \le B_d$, $p \mid D u_i - E_i$) | `exists_simultaneous_mod_approx` |
| **Lemma 2.3** | Adjugate divisibility $g \mid \det M_R(a, D, \mathbf{b})$ | `cyclicResultantMatrix_dvd_det` |
| **Proposition 2.4** | Unique cyclic-shift $\ell$-adic valuation non-vanishing lock $\det M_R \neq 0$ | `cyclicResultantMatrix_det_ne_zero_of_unique_padic_min` |
| **Proposition 2.5** | Fractional-power weighted $L^1$ determinant bound $\|\det M_R\| \le (\|U\| H)^D a^{M_{\mathrm{span}}}$ | `cyclicResultantMatrix_det_natAbs_bound` |
| **Lemma 3.1** | Closed-form double-exponential carry-merge height bound $H_k \le (2H)^{\gamma^k}$ | `carryMergeHeight_le_rpow` |
| **Proposition 3.2** | Finite $\ell$-adic valuation-collision carry-merging induction ($v_\ell(a) = 1$) | `exists_collision_free_carry_merge` |
| **Theorem 1.2** | Box-supported polynomial-weight toric GCD bound (arbitrary $a \ge 2$) | `toric_box_coprime_gcd_bound` |
| **Theorem 1.3** | Nonlinear multivariate toric GCD bound with dimension–degree decoupling | `multivariate_toric_gcd_bound` |
| **Theorem 1.1(a)** | Moving $w$-term exponential polynomial GCD bound ($\ell \nmid c_j$, arbitrary $a \ge 2$) | `moving_exp_poly_gcd_bound_coprime` |
| **Theorem 1.1(b)** | Moving $w$-term exponential polynomial GCD bound (general $c_j$, $v_\ell(a) = 1$) | `moving_exp_poly_gcd_bound_general` |
| **Proposition 3.4(a)** | Perfect-power base $a = b^e$ binomial exponential GCD counterexample | `perfect_power_base_binomial_exponential_gcd` |
| **Proposition 3.4(b)** | Composite exponent $n$ proper-divisor binomial GCD counterexample | `composite_exponent_binomial_exponential_gcd` |
| **Section 5.1** | Multiplicativity of quadratic norm on $\mathbb{Z}[X]/(X^2 - P_L X + Q_L)$ | `quadNorm_mul` |
| **Theorem 1.4(a)** | Non-unit ($\|Q_L\| \ge 2$) quadratic Lucas homogeneous norm effective GCD bound | `quadratic_lucas_nonunit_homog_gcd_bound` |
| **Theorem 1.4(b)** | Unit-torus $U_p(7,1)$ fixed-height four-term Fibonacci $F_{2p}$ exponential breakdown | `quadratic_lucas_unit_torus_exponential_breakdown` |
| **Corollary 6.1** | Base-$10$ repunit $(10^p - 1)/9$ arbitrary-weight collision subexponential bound | `base_ten_repunit_eliminates_arbitrary_weight_collisions` |

---

## 4. 中文审阅说明（Chinese Summary for Reviewers）

本仓库托管 **Yanze Zhang**（深圳大学 / Shenzhen University）关于**《零子空间定理下移动指数多项式与环面轨道的有效次指数最大公因子上界》**的完整论文手稿（[`paper/main.pdf`](paper/main.pdf)，26 页，含完整纸面证明、多尺度数值基准与 19 篇核验文献）及独立 Lean 4（`v4.36.0` + `Mathlib v4.36.0`）形式化验证伴随库：

- **100% 全定理无条件零公理机械化**：五层共 18 条公开定理全部直接构建于 Lean 标准基础三公理 `{propext, Classical.choice, Quot.sound}` 之上，**零 `sorry`、零自定义 `axiom`、零外部 `Prop` 条件假设**；
- **核心数学机制**：通过联立模同余 Dirichlet 抽屉阈值 $B_d(p) = \lfloor p^{d/(d+1)} \rfloor$ 与单变量 $D \times D$ $a$-循环结式矩阵 $M_R \in M_{D \times D}(\mathbb{Z})$，彻底避开 Schmidt 子空间定理的非有效性与 Minkowski 第二定理加 Hadamard 不等式的 $d^{d/2}$ 维度膨胀，在单底数移动指数多项式（慢发散权重 $w(p) = o(\frac{\log p}{\log\log\log p})$ 与 $O(\sqrt{\log p})$）、多项式级发散权重高维盒（$|U| = o(p^{d/(d+1)})$）、多元非线性超曲面轨道以及非单位二次 Lucas 序列（$|Q_L| \ge 2$，并与单位环面 $U_p(7,1)$ 的 Fibonacci $F_{2p}$ 指数级崩溃形成精确充要分岔）上给出完全显式有效的带重数次指数 GCD 上界。

---

## Citation

```bibtex
@misc{Zhang2026ToricCyclicResultantGcd,
  author       = {Zhang, Yanze},
  title        = {Effective Subexponential Greatest Common Divisor Bounds for Moving Exponential Polynomials and Toric Orbits Without the Subspace Theorem},
  year         = {2026},
  note         = {Preprint and Lean 4 mechanized companion (\texttt{v4.36.0} / \texttt{Mathlib v4.36.0}), directory \emph{Effective Subexponential Toric and Exponential-Polynomial GCD Bounds}},
  howpublished = {\url{https://github.com/XuJiuqingOfficial/math}}
}
```

## Acknowledgements & License

Built on [`leanprover-community/mathlib4`](https://github.com/leanprover-community/mathlib4) (`v4.36.0`). Released under the [Apache-2.0 License](LICENSE).
