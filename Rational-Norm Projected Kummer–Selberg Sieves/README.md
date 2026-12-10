# RationalNormKummerSieve — Lean 4 Formalization

**Author:** Yanze Zhang (Shenzhen University · `LittleTina098@163.com`)  
**Toolchain:** `leanprover/lean4:v4.36.0` · **Dependency:** `mathlib4 @ v4.36.0`  
**Custom Axioms:** `0` · **`sorry` / `admit`:** `0`

## 1. Overview (基本描述)

This directory contains a standalone Lean 4 (`v4.36.0` + `Mathlib v4.36.0`) formalization library (`RationalNormKummerSieve`) extending `Mathlib.NumberTheory.SelbergSieve` (Arend Mellendijk, 2024). It formalizes 19 public theorems organized into five layers:

1. **Layer 1 (7 unconditional theorems):** Extremal closure of `Mathlib.NumberTheory.SelbergSieve` — explicit Möbius-inverted optimal weights $w_d$, positivity $G(s) \ge 1 > 0$, diagonalized extremal main term $\mathrm{mainSum}(\lambda^{(2)}(w_{\mathrm{opt}})) = G(s)^{-1}$, uniform weight bound $|w_d| \le 1$, and the level-truncated fundamental upper bound with $3^{\omega(d)}$ remainder weights.
2. **Layer 2 (5 unconditional theorems):** Exact `{m, 0}` root-count dichotomy for $x^m = a$ in $(\mathbb{Z}/q\mathbb{Z})^\times$ ($q$ prime, $m \mid q - 1$, $a \neq 0$) and pointwise $\{0, 1\}$ character orthogonality over primitive $m$-th roots of unity in $\mathbb{C}$.
3. **Layer 3 (1 unconditional theorem):** Rational-norm Kummer–Selberg exchange inequality coupling a pointwise non-negative Kummer indicator decomposition with optimal Selberg $\Lambda^2$-weights on rational integer moduli $d \le s.\mathrm{level}$.
4. **Layer 4 (3 unconditional theorems):** Heath-Brown factor-list interval dichotomy ($1 \le D$, $D^3 \le X$), rational-norm distribution exponent balance identities, and uniform $< 2$ upper bound for finite odd-prime singular-series flattening products $\prod_{p \in S} \frac{p-1}{p-2}\frac{p-1}{p} < 2$.
5. **Layer 5 (3 conditional closure theorems, zero custom axioms):** Master sieve upper bounds and base-$10$ specialization taking the level-$s.\mathrm{level}$ rational remainder and character-oscillation error bound $\le E$ as an explicit `Prop` hypothesis `RationalNormHeckeDispersionSpec` (rather than proving analytic $L$-function estimates inside Lean).

All declarations depend exclusively on Lean's standard foundational axioms `{propext, Classical.choice, Quot.sound}`. Nothing in this library constitutes a proof of the Repunit Prime Conjecture (which remains open).

### Directory Layout & Verification

- [`RationalNormKummerSieve/Core.lean`](RationalNormKummerSieve/Core.lean) & [`RationalNormKummerSieve.lean`](RationalNormKummerSieve.lean) — Full Lean 4 formalization (1,635 lines).
- [`scripts/AxiomAudit.lean`](scripts/AxiomAudit.lean) — `#print axioms` audit script for all 19 public theorems.
- [`lakefile.lean`](lakefile.lean) & [`lean-toolchain`](lean-toolchain) — Lake build configuration pinned to `v4.36.0`.

```bash
git clone https://github.com/XuJiuqingOfficial/math.git
cd "math/Rational-Norm Projected Kummer–Selberg Sieves"

lake exe cache get
lake build
lake env lean scripts/AxiomAudit.lean
```

---

## 2. Core Definitions (`namespace RationalNormKummerSieve`)

For `s : SelbergSieve` (from `Mathlib.NumberTheory.SelbergSieve`, carrying finite `s.support : Finset ℕ`, non-negative `s.weights : ℕ → ℝ`, squarefree `s.prodPrimes : ℕ`, multiplicative density `s.nu : ℕ → ℝ` with `0 ≤ s.nu p < 1` for `p ∣ s.prodPrimes`, `s.selbergTerms l = ∏ p ∈ l.primeFactors, s.nu p / (1 - s.nu p)`, `s.totalMass`, `s.rem d`, `s.siftedSum`, and `1 ≤ s.level : ℝ`):

- **`levelDivisors s : Finset ℕ`**  
  $$\mathcal{D}_y(s) := \bigl\{\, l \in \mathrm{divisors}(s.\mathrm{prodPrimes}) \;\big|\; (l : \mathbb{R})^2 \le s.\mathrm{level} \,\bigr\}.$$
- **`selbergGainSum s : ℝ`**  
  $$G(s) := \sum_{l \in \mathcal{D}_y(s)} s.\mathrm{selbergTerms}(l).$$
- **`selbergOptWeights s (d : ℕ) : ℝ`**  
  $$w_{\mathrm{opt}}(s, d) := \begin{cases} \dfrac{\mu(d)}{s.\nu(d)\, G(s)} \displaystyle\sum_{\substack{l \in \mathcal{D}_y(s) \\ d \mid l}} s.\mathrm{selbergTerms}(l) & \text{if } d \in \mathcal{D}_y(s), \\[10pt] 0 & \text{otherwise.} \end{cases}$$
- **`siftedKummerSum (s : BoundingSieve) (ind : ℕ → ℝ) : ℝ`**  
  $$\mathcal{S}(s, \mathrm{ind}) := \sum_{\substack{n \in s.\mathrm{support} \\ \gcd(s.\mathrm{prodPrimes},\, n) = 1}} s.\mathrm{weights}(n) \cdot \mathrm{ind}(n).$$
- **`ratNormTheta (d : ℕ) : ℝ`** and **`stemSieveMultiplier (m : ℕ) : ℝ`**  
  $$\theta_{\mathrm{rat}}(d) := \frac{2}{2d + 1}, \qquad \mathcal{M}_{\mathrm{stem}}(m) := \frac{1}{m} \cdot \frac{1/2}{\theta_{\mathrm{rat}}(m)}.$$
- **`RationalNormHeckeDispersionSpec s m δ₂ J_osc χ E : Prop`**  
  Explicit `Prop` hypothesis stating that the level-truncated rational series remainder and character oscillation sum satisfy:
  $$\frac{\delta_2}{m} \sum_{\substack{d \mid s.\mathrm{prodPrimes} \\ d \le s.\mathrm{level}}} 3^{\omega(d)} |s.\mathrm{rem}(d)| + \frac{1}{m} \sum_{j \in J_{\mathrm{osc}}} \sum_{\substack{d \mid s.\mathrm{prodPrimes} \\ d \le s.\mathrm{level}}} 3^{\omega(d)} \left| \sum_{\substack{n \in s.\mathrm{support} \\ d \mid n}} s.\mathrm{weights}(n)\, \chi_j(n) \right| \le E,$$
  where $\omega(d) = d.\mathrm{primeFactors}.\mathrm{card}$.

---

## 3. Precise Statements of Formalized Theorems (定理精准表述)

### Layer 1: Extremal Closure of `Mathlib.NumberTheory.SelbergSieve` (Unconditional)

1. **`selbergGainSum_ge_one`** — For every `s : SelbergSieve`, $G(s) \ge 1$.
   ```lean
   theorem selbergGainSum_ge_one (s : SelbergSieve) : 1 ≤ selbergGainSum s
   ```
2. **`selbergGainSum_pos`** — For every `s : SelbergSieve`, $G(s) > 0$.
   ```lean
   theorem selbergGainSum_pos (s : SelbergSieve) : 0 < selbergGainSum s
   ```
3. **`selbergOptWeights_one_and_support`** — For every `s : SelbergSieve`, $w_{\mathrm{opt}}(s, 1) = 1$, and $w_{\mathrm{opt}}(s, d) = 0$ for all $d \notin \mathcal{D}_y(s)$.
   ```lean
   theorem selbergOptWeights_one_and_support (s : SelbergSieve) :
       selbergOptWeights s 1 = 1 ∧ ∀ d, d ∉ levelDivisors s → selbergOptWeights s d = 0
   ```
4. **`upperMoebius_lambdaSquared_selbergOptWeights`** — For every `s : SelbergSieve`, the squared sieve weights $\lambda^{(2)}(w_{\mathrm{opt}}(s))$ satisfy `BoundingSieve.IsUpperMoebius` (valid upper-bound sieve indicator $\ge \mathbf{1}_{\gcd(P, n) = 1}$).
   ```lean
   theorem upperMoebius_lambdaSquared_selbergOptWeights (s : SelbergSieve) :
       BoundingSieve.IsUpperMoebius (BoundingSieve.lambdaSquared (selbergOptWeights s))
   ```
5. **`selberg_mainSum_optWeights_eq_inv_gainSum`** — For every `s : SelbergSieve`, the diagonalized Selberg main term evaluated at $w_{\mathrm{opt}}(s)$ equals $G(s)^{-1}$:
   ```lean
   theorem selberg_mainSum_optWeights_eq_inv_gainSum (s : SelbergSieve) :
       s.mainSum (BoundingSieve.lambdaSquared (selbergOptWeights s)) = (selbergGainSum s)⁻¹
   ```
6. **`abs_selbergOptWeights_le_one`** — For every `s : SelbergSieve` and every $d \in \mathbb{N}$, $|w_{\mathrm{opt}}(s, d)| \le 1$.
   ```lean
   theorem abs_selbergOptWeights_le_one (s : SelbergSieve) (d : ℕ) :
       |selbergOptWeights s d| ≤ 1
   ```
7. **`selberg_sieve_fundamental_level_bound`** — For every `s : SelbergSieve`,
   $$s.\mathrm{siftedSum} \le \frac{s.\mathrm{totalMass}}{G(s)} + \sum_{\substack{d \mid s.\mathrm{prodPrimes} \\ d \le s.\mathrm{level}}} 3^{\omega(d)} |s.\mathrm{rem}(d)|.$$
   ```lean
   theorem selberg_sieve_fundamental_level_bound (s : SelbergSieve) :
       s.siftedSum ≤
         s.totalMass / selbergGainSum s +
           ∑ d ∈ (Nat.divisors s.prodPrimes).filter (fun d : ℕ => (d : ℝ) ≤ s.level),
             (3 : ℝ) ^ d.primeFactors.card * |s.rem d|
   ```

### Layer 2: Local `{m, 0}` Root Dichotomy and Kummer Character Orthogonality (Unconditional)

8. **`stem_field_degree_one_root_dichotomy`** — Let $q$ be prime, $m > 0$ with $m \mid (q - 1)$, and $a \in (\mathbb{Z}/q\mathbb{Z})^\times$ ($a \neq 0$). The number of roots $x \in \mathbb{Z}/q\mathbb{Z}$ satisfying $x^m = a$ is exactly $m$ if $a^{(q-1)/m} = 1$, and $0$ otherwise.
   ```lean
   theorem stem_field_degree_one_root_dichotomy (q m : ℕ) [Fact q.Prime]
       (hm : 0 < m) (hmq : m ∣ q - 1) (a : ZMod q) (ha : a ≠ 0) :
       (if a ^ ((q - 1) / m) = 1 then m else 0) =
         (Finset.univ.filter (fun x : ZMod q => x ^ m = a)).card
   ```
9. **`stem_field_degree_one_root_dichotomy_real`** — Real-normalized $1/m$ projection of Theorem 8: under the same hypotheses, $\mathbf{1}_{a^{(q-1)/m} = 1} = \frac{1}{m} \#\{x \in \mathbb{Z}/q\mathbb{Z} : x^m = a\}$ in $\mathbb{R}$.
   ```lean
   theorem stem_field_degree_one_root_dichotomy_real (q m : ℕ) [Fact q.Prime]
       (hm : 0 < m) (hmq : m ∣ q - 1) (a : ZMod q) (ha : a ≠ 0) :
       (if a ^ ((q - 1) / m) = 1 then (1 : ℝ) else 0) =
         ((Finset.univ.filter (fun x : ZMod q => x ^ m = a)).card : ℝ) / (m : ℝ)
   ```
10. **`kummer_character_orthogonality_indicator`** — For $m > 0$, any primitive $m$-th root of unity $\zeta \in \mathbb{C}$, and any $e \in \mathbb{N}$, $\frac{1}{m} \sum_{j=0}^{m-1} (\zeta^e)^j = 1$ if $m \mid e$, and $0$ otherwise.
    ```lean
    theorem kummer_character_orthogonality_indicator {m : ℕ} (hm : 0 < m)
        {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (e : ℕ) :
        (∑ j ∈ Finset.range m, (ζ ^ e) ^ j) / (m : ℂ) = if m ∣ e then (1 : ℂ) else 0
    ```
11. **`kummer_character_orthogonality_indicator_mul`** — Product-exponent form of Theorem 10: $\frac{1}{m} \sum_{j=0}^{m-1} \zeta^{j e} = \mathbf{1}_{m \mid e}$ in $\mathbb{C}$.
    ```lean
    theorem kummer_character_orthogonality_indicator_mul {m : ℕ} (hm : 0 < m)
        {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (e : ℕ) :
        (∑ j ∈ Finset.range m, ζ ^ (j * e)) / (m : ℂ) = if m ∣ e then (1 : ℂ) else 0
    ```
12. **`kummer_character_orthogonality_indicator_re`** — Real-part projection of Theorem 11: $\operatorname{Re}\bigl(\frac{1}{m} \sum_{j=0}^{m-1} \zeta^{j e}\bigr) = \mathbf{1}_{m \mid e}$ in $\mathbb{R}$.
    ```lean
    theorem kummer_character_orthogonality_indicator_re {m : ℕ} (hm : 0 < m)
        {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (e : ℕ) :
        ((∑ j ∈ Finset.range m, ζ ^ (j * e)) / (m : ℂ)).re = if m ∣ e then (1 : ℝ) else 0
    ```

### Layer 3: Rational-Norm Kummer–Selberg Exchange Inequality (Unconditional)

13. **`kummer_selberg_rational_norm_exchange_bound`** — Let `s : SelbergSieve`, $m > 0$, $\delta_2 \in \mathbb{N}$, and let $\mathrm{ind} : \mathbb{N} \to \mathbb{R}$ satisfy $\mathrm{ind}(n) \ge 0$ and $\mathrm{ind}(n) = \frac{\delta_2}{m} + \frac{1}{m} \sum_{j \in J_{\mathrm{osc}}} \chi_j(n)$ for all $n \in s.\mathrm{support}$. Multiplying by $\lambda^{(2)}(w_{\mathrm{opt}}(s))(n) \ge \mathbf{1}_{\gcd(P,n)=1}$ and exchanging summation separates the $\frac{\delta_2}{m} \frac{s.\mathrm{totalMass}}{G(s)}$ main term from rational-modulus remainder sums over $d \le s.\mathrm{level}$:
    ```lean
    theorem kummer_selberg_rational_norm_exchange_bound
        (s : SelbergSieve) (m δ₂ : ℕ) (hm : 0 < m)
        (ind : ℕ → ℝ) (hind_nonneg : ∀ n ∈ s.support, 0 ≤ ind n)
        {ι : Type*} (J_osc : Finset ι) (χ : ι → ℕ → ℝ)
        (hind_decomp : ∀ n ∈ s.support,
          ind n = (δ₂ : ℝ) / (m : ℝ) + (1 / (m : ℝ)) * ∑ j ∈ J_osc, χ j n) :
        siftedKummerSum s.toBoundingSieve ind ≤
          ((δ₂ : ℝ) / (m : ℝ)) * (s.totalMass / selbergGainSum s) +
          ((δ₂ : ℝ) / (m : ℝ)) *
            (∑ d ∈ (Nat.divisors s.prodPrimes).filter (fun d : ℕ => (d : ℝ) ≤ s.level),
              (3 : ℝ) ^ d.primeFactors.card * |s.rem d|) +
          (1 / (m : ℝ)) * ∑ j ∈ J_osc,
            ∑ d ∈ (Nat.divisors s.prodPrimes).filter (fun d : ℕ => (d : ℝ) ≤ s.level),
              (3 : ℝ) ^ d.primeFactors.card *
                |∑ n ∈ s.support, if d ∣ n then s.weights n * χ j n else 0|
    ```

### Layer 4: Interval Dichotomy, Exponent Balance, and Odd-Prime Spike Flattening (Unconditional)

14. **`heath_brown_typeI_typeII_interval_dichotomy`** — Let $D, X \in \mathbb{R}$ satisfy $1 \le D$ and $D^3 \le X$, and let `xs : List ℝ` be any finite list of reals $\ge 1$ whose product equals $X$. Then either `xs` admits a sublist `ys` with $D \le \prod ys \le X / D$, or `xs` contains a single element $x > X / D$.
    ```lean
    theorem heath_brown_typeI_typeII_interval_dichotomy (D X : ℝ) (hD : 1 ≤ D) (hDX : D ^ 3 ≤ X)
        (xs : List ℝ) (hxs_ge : ∀ x ∈ xs, 1 ≤ x) (hxs_prod : xs.prod = X) :
        (∃ ys : List ℝ, ys.Sublist xs ∧ D ≤ ys.prod ∧ ys.prod ≤ X / D) ∨
          (∃ x ∈ xs, X / D < x)
    ```
15. **`rational_norm_distribution_level_and_stem_multiplier`** — Algebraic identities and bounds for $\theta_{\mathrm{rat}}(d) = \frac{2}{2d+1}$ and $\mathcal{M}_{\mathrm{stem}}(m) = \frac{2m+1}{4m} \in (\frac{1}{2}, \frac{5}{8}] < \varphi(m)$ ($m \ge 3$):
    ```lean
    theorem rational_norm_distribution_level_and_stem_multiplier :
        (∀ d : ℕ, 1 ≤ d →
          ratNormTheta d = (1 - ratNormTheta d) * (2 / (2 * (d : ℝ) - 1))) ∧
        (∀ d : ℕ, 3 ≤ d → ratNormTheta d < 1 / 3) ∧
        (∀ m : ℕ, 2 ≤ m →
          stemSieveMultiplier m = (2 * (m : ℝ) + 1) / (4 * (m : ℝ)) ∧
            (1 / 2 : ℝ) < stemSieveMultiplier m ∧ stemSieveMultiplier m ≤ 5 / 8) ∧
        (∀ m : ℕ, 3 ≤ m → stemSieveMultiplier m < (Nat.totient m : ℝ))
    ```
16. **`cyclotomic_hecke_primorial_spike_flattening`** — (i) For every $m \ge 2$, $\frac{2\varphi(m) + 1}{4m} \le \frac{3}{4} \frac{\varphi(m)}{m}$; (ii) for every finite set $S$ of odd primes ($p \ge 3$), $\prod_{p \in S} \bigl(\frac{p-1}{p-2} \cdot \frac{p-1}{p}\bigr) < 2$.
    ```lean
    theorem cyclotomic_hecke_primorial_spike_flattening :
        (∀ m : ℕ, 2 ≤ m →
          (2 * (Nat.totient m : ℝ) + 1) / (4 * (m : ℝ)) ≤
            (3 / 4 : ℝ) * ((Nat.totient m : ℝ) / (m : ℝ))) ∧
        (∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 3 ≤ p) →
          (∏ p ∈ S, (((p : ℝ) - 1) / ((p : ℝ) - 2) * (((p : ℝ) - 1) / (p : ℝ)))) < 2)
    ```

### Layer 5: Conditional Closure Under Explicit `RationalNormHeckeDispersionSpec` (Zero Custom Axioms)

> **Epistemic note:** Theorems 17–19 explicitly assume `hspec : RationalNormHeckeDispersionSpec ...` as a `Prop` parameter; they do not formalize complex-analytic zero-free regions or large-sieve estimates in Lean.

17. **`rational_norm_kummer_sieve_master_theorem`** — Combining Theorem 13 with `hspec : RationalNormHeckeDispersionSpec s m δ₂ J_osc χ E` yields $\mathcal{S}(s, \mathrm{ind}) \le \frac{\delta_2}{m} \frac{s.\mathrm{totalMass}}{G(s)} + E$.
    ```lean
    theorem rational_norm_kummer_sieve_master_theorem
        (s : SelbergSieve) (m δ₂ : ℕ) (hm : 0 < m)
        (ind : ℕ → ℝ) (hind_nonneg : ∀ n ∈ s.support, 0 ≤ ind n)
        {ι : Type*} (J_osc : Finset ι) (χ : ι → ℕ → ℝ) (E : ℝ)
        (hind_decomp : ∀ n ∈ s.support,
          ind n = (δ₂ : ℝ) / (m : ℝ) + (1 / (m : ℝ)) * ∑ j ∈ J_osc, χ j n)
        (hspec : RationalNormHeckeDispersionSpec s m δ₂ J_osc χ E) :
        siftedKummerSum s.toBoundingSieve ind ≤
          ((δ₂ : ℝ) / (m : ℝ)) * (s.totalMass / selbergGainSum s) + E
    ```
18. **`rational_norm_kummer_sieve_flattening_corollary`** — Under the hypotheses of Theorem 17 with $m \ge 2$, a finite set $S$ of odd primes ($p \ge 3$), $B_{\mathrm{base}} \ge 0$, $\frac{\varphi(m)}{m} \le \prod_{p \in S}\frac{p-1}{p}$, and $\frac{s.\mathrm{totalMass}}{G(s)} \le B_{\mathrm{base}} \frac{2\varphi(m)+1}{4} \prod_{p \in S}\frac{p-1}{p-2}$, Theorem 16 collapses the main term to $\mathcal{S}(s, \mathrm{ind}) \le \frac{3}{2} \delta_2 B_{\mathrm{base}} + E$.
    ```lean
    theorem rational_norm_kummer_sieve_flattening_corollary
        (s : SelbergSieve) (m δ₂ : ℕ) (hm : 2 ≤ m)
        (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
        (B_base : ℝ) (hB : 0 ≤ B_base)
        (hphi_ratio : (Nat.totient m : ℝ) / (m : ℝ) ≤ ∏ p ∈ S, (((p : ℝ) - 1) / (p : ℝ)))
        (hlevel_spike : s.totalMass / selbergGainSum s ≤
          B_base * ((2 * (Nat.totient m : ℝ) + 1) / 4) *
            ∏ p ∈ S, (((p : ℝ) - 1) / ((p : ℝ) - 2)))
        (ind : ℕ → ℝ) (hind_nonneg : ∀ n ∈ s.support, 0 ≤ ind n)
        {ι : Type*} (J_osc : Finset ι) (χ : ι → ℕ → ℝ) (E : ℝ)
        (hind_decomp : ∀ n ∈ s.support,
          ind n = (δ₂ : ℝ) / (m : ℝ) + (1 / (m : ℝ)) * ∑ j ∈ J_osc, χ j n)
        (hspec : RationalNormHeckeDispersionSpec s m δ₂ J_osc χ E) :
        siftedKummerSum s.toBoundingSieve ind ≤
          ((3 / 2 : ℝ) * (δ₂ : ℝ)) * B_base + E
    ```
19. **`base_ten_shifted_prime_kummer_sieve_bound`** — Base-$10$ instantiation for primes $q \notin \{2, 5\}$ with $m \ge 1$, $m \mid (q - 1)$, primitive $m$-th root $\zeta \in \mathbb{C}$, and `hspec` for $\delta_2 = 1$ on `Finset.Ico 1 m`: simultaneously verifies $(10 : \mathrm{ZMod}\; q) \neq 0$, the local $1/m$ root-count identity for $x^m = 10$ in $\mathbb{Z}/q\mathbb{Z}$, and $\mathcal{S}(s, \mathbf{1}_{m \mid e(\cdot)}) \le \frac{1}{m} \frac{s.\mathrm{totalMass}}{G(s)} + E$.
    ```lean
    theorem base_ten_shifted_prime_kummer_sieve_bound
        (q m : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (hq5 : q ≠ 5)
        (hm : 1 ≤ m) (hmq : m ∣ q - 1)
        (s : SelbergSieve)
        {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (e : ℕ → ℕ) (E : ℝ)
        (hspec : RationalNormHeckeDispersionSpec s m 1 (Finset.Ico 1 m)
          (fun j n => (ζ ^ (j * e n)).re) E) :
        (10 : ZMod q) ≠ 0 ∧
        (if (10 : ZMod q) ^ ((q - 1) / m) = 1 then (1 : ℝ) else 0) =
          ((Finset.univ.filter (fun x : ZMod q => x ^ m = (10 : ZMod q))).card : ℝ) / (m : ℝ) ∧
        siftedKummerSum s.toBoundingSieve (fun n => if m ∣ e n then (1 : ℝ) else 0) ≤
          (1 / (m : ℝ)) * (s.totalMass / selbergGainSum s) + E
    ```

---

## License

Built on [`leanprover-community/mathlib4`](https://github.com/leanprover-community/mathlib4) (`v4.36.0`), extending `Mathlib.NumberTheory.SelbergSieve` by Arend Mellendijk (2024). Released under the [Apache-2.0 License](LICENSE).
