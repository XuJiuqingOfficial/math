# ToricCyclicResultantGcd — Lean 4 Formalization

**Author:** Yanze Zhang (Shenzhen University · `LittleTina098@163.com`)  
**Toolchain:** `leanprover/lean4:v4.36.0` · **Dependency:** `mathlib4 @ v4.36.0`  
**Custom Axioms:** `0` · **External `Prop` Hypotheses:** `0` · **`sorry` / `admit`:** `0`

## 1. Overview (基本描述)

This directory contains a standalone, 100% unconditional Lean 4 (`v4.36.0` + `Mathlib v4.36.0`) formalization library (`ToricCyclicResultantGcd`) establishing explicit, effective subexponential upper bounds for greatest common divisors of moving exponential polynomials, box-supported toric sums, multivariate polynomial evaluations on toric orbits, and non-unit quadratic Lucas sequences, without invoking Schmidt's Subspace Theorem or Minkowski's Second Theorem.

The 18 public theorems are organized into five layers:

1. **Layer 1 (3 unconditional theorems):** Simultaneous modular Dirichlet pigeonhole approximation at threshold $B_d(p) = \lfloor p^{d/(d+1)} \rfloor < p$ (`dirichletBound`), producing a shared denominator $1 \le D \le B_d(p)$ and $|E_i| \le B_d(p)$ with $p \mid (D u_i - E_i)$ for all $1 \le i \le d$, without $d^{d/2}$ Hadamard inflation.
2. **Layer 2 (3 unconditional theorems):** Algebra and $\ell$-adic valuation theory of the $D \times D$ integer $a$-circulant resultant matrix $M_R(a, D, \mathbf{b}) \in M_{D \times D}(\mathbb{Z})$ — elementary integer adjugate divisibility, unique cyclic-shift permutation $\ell$-adic non-vanishing lock $\det(M_R) \neq 0$, and fractional-power weighted column-$L^1$ determinant bound $|\det(M_R)| \le (|U|\cdot H)^D a^{M_{\mathrm{span}}}$.
3. **Layer 3 (6 unconditional theorems):** Finite $\ell$-adic valuation-collision carry-merging induction modulo $a^p - 1$ when $v_\ell(a) = 1$, together with four general effective subexponential GCD upper bounds:
   - box-supported mod-$p$ injective sums with $\ell$-coprime coefficients for **every** base $a \ge 2$ (`toric_box_coprime_gcd_bound`, allowing polynomial-size supports $|U| = o(p^{d/(d+1)})$);
   - arbitrary multivariate integer polynomials evaluated along arbitrary (possibly resonant) toric orbits when $v_\ell(a) = 1$ (`multivariate_toric_gcd_bound`, decoupling dimension $d$, partial degrees $K_i$, and sparsity $|U|$);
   - moving $w$-term univariate exponential polynomials $\sum_{j=0}^{w-1} c_j a^{u_j}$ modulo $a^p - 1$ in both the $\ell$-coprime regime (`moving_exp_poly_gcd_bound_coprime`, arbitrary $a \ge 2$) and the general integer-coefficient regime (`moving_exp_poly_gcd_bound_general`, $v_\ell(a) = 1$).
4. **Layer 4 (5 unconditional theorems):** Sharpness counterexamples for perfect-power bases $a = b^e$ ($e \ge 2, p \nmid e$) and composite exponents $n$, plus the quadratic Lucas sequence dichotomy over $\mathcal{R}_{P_L, Q_L} = \mathbb{Z}[X]/(X^2 - P_L X + Q_L)$: effective subexponential norm-GCD bound $(wH)^{2 B_{w-1}(p)}(|P_L|+|Q_L|)^{6 B_{w-1}(p)}$ in the non-unit regime $|Q_L| \ge 2$ (`quadratic_lucas_nonunit_homog_gcd_bound`) versus an explicit fixed-height ($H = 8, w = 4$) non-degenerate construction on the unit torus $U_p(7, 1)$ whose norm shares the exponentially growing Fibonacci divisor $F_{2p}$ with $U_p(7, 1)$ for every prime $p \ge 7$ (`quadratic_lucas_unit_torus_exponential_breakdown`).
5. **Layer 5 (1 unconditional theorem):** Specialization of the general univariate moving bound to decimal repunits $R_{10}(p) = (10^p - 1)/9$ via $v_5(10) = 1$ (`base_ten_repunit_eliminates_arbitrary_weight_collisions`).

Every declaration compiles unconditionally from Lean's three standard foundational axioms `{propext, Classical.choice, Quot.sound}`. Note that the Repunit Prime Conjecture and effective bounds for two multiplicatively independent bases $\gcd(a^n - 1, b^n - 1)$ remain open problems.

### Directory Layout & Verification

- [`ToricCyclicResultantGcd/Core.lean`](ToricCyclicResultantGcd/Core.lean) & [`ToricCyclicResultantGcd.lean`](ToricCyclicResultantGcd.lean) — Full Lean 4 formalization (4,412 lines).
- [`scripts/AxiomAudit.lean`](scripts/AxiomAudit.lean) — `#print axioms` audit script for all 18 public theorems.
- [`lakefile.lean`](lakefile.lean) & [`lean-toolchain`](lean-toolchain) — Lake build configuration pinned to `v4.36.0`.

```bash
git clone https://github.com/XuJiuqingOfficial/math.git
cd "math/Effective Subexponential Toric and Exponential-Polynomial GCD Bounds"

lake exe cache get
lake build
lake env lean scripts/AxiomAudit.lean
```

---

## 2. Core Definitions (`namespace ToricCyclicResultantGcd`)

- **`dirichletBound (p d : ℕ) : ℕ`**  
  Defined via `Nat.find` as the least natural number $B$ satisfying $p^d < (B + 1)^{d + 1}$ (equal to $\lfloor p^{d/(d+1)} \rfloor$ whenever $p \ge 2$ and $d \ge 1$).
- **`cyclicResultantMatrix (a : ℤ) (D : ℕ) (b : Fin D → ℤ) : Matrix (Fin D) (Fin D) ℤ`**  
  The $D \times D$ $a$-circulant integer matrix whose $(i, j)$-entry ($0 \le i, j < D$) is:
  $$\bigl(M_R(a, D, \mathbf{b})\bigr)_{i, j} := \begin{cases} b_{i - j} & \text{if } j \le i, \\ a \cdot b_{i + D - j} & \text{if } i < j. \end{cases}$$
- **`carryMergeStep (a ℓ H : ℕ) : ℕ`** and **`carryMergeHeight (a ℓ H : ℕ) : ℕ → ℕ`**  
  $$\mathrm{carryMergeStep}(a, \ell, H) := H \cdot a^{\lfloor \log_\ell H \rfloor} + H, \qquad H_0 := H, \quad H_{k+1} := \mathrm{carryMergeStep}(a, \ell, H_k),$$
  where $\lfloor \log_\ell H \rfloor$ is `Nat.log ℓ H`.
- **`QuadRing (P_L Q_L : ℤ)`**, **`quadAlpha`**, **`quadBeta`**, **`quadNorm`**, **`lucasU`**, **`quadEmbed71`**  
  `QuadRing P_L Q_L` is a `CommRing` structure on $\mathbb{Z} \times \mathbb{Z}$ representing $\mathbb{Z}[X]/(X^2 - P_L X + Q_L)$ in basis $\{1, \alpha\}$, with:
  - `quadAlpha P_L Q_L := ⟨0, 1⟩` ($\alpha^2 = P_L \alpha - Q_L$) and `quadBeta P_L Q_L := ⟨P_L, -1⟩` ($\alpha + \beta = P_L$, $\alpha\beta = Q_L$);
  - `quadNorm P_L Q_L ⟨x, y⟩ := x^2 + P_L * x * y + Q_L * y^2`;
  - `lucasU P_L Q_L : ℕ → ℤ` defined recursively by $U_0 = 0$, $U_1 = 1$, $U_{n+2} = P_L U_{n+1} - Q_L U_n$;
  - `quadEmbed71 : QuadRing 7 1 →+* ℝ` sending `⟨x, y⟩ ↦ (x : ℝ) + (y : ℝ) * φ^4`, where $\varphi = \frac{1+\sqrt{5}}{2}$ is `Real.goldenRatio`.

---

## 3. Precise Statements of Formalized Theorems (定理精准表述)

### Layer 1: Simultaneous Modular Dirichlet Approximation (Unconditional)

1. **`dirichletBound_spec`** — For integers $p \ge 2$ and $d \ge 1$, $B := \mathrm{dirichletBound}(p, d)$ satisfies $B^{d+1} \le p^d < (B + 1)^{d+1}$ and $1 \le B < p$.
   ```lean
   theorem dirichletBound_spec {p d : ℕ} (hp : 2 ≤ p) (_hd : 1 ≤ d) :
       dirichletBound p d ^ (d + 1) ≤ p ^ d ∧
         p ^ d < (dirichletBound p d + 1) ^ (d + 1) ∧
         1 ≤ dirichletBound p d ∧
         dirichletBound p d < p
   ```
2. **`dirichletBound_le_rpow`** — Over $\mathbb{R}$, for $p \ge 2$ and $d \ge 1$, $\mathrm{dirichletBound}(p, d) \le p^{d/(d+1)}$.
   ```lean
   theorem dirichletBound_le_rpow {p d : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) :
       (dirichletBound p d : ℝ) ≤ (p : ℝ) ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ))
   ```
3. **`exists_simultaneous_mod_approx`** — For $p \ge 2$, $d \ge 1$, and any tuple $u : \mathrm{Fin}\; d \to \mathbb{Z}$, there exist $D \in \mathbb{N}$ and $E : \mathrm{Fin}\; d \to \mathbb{Z}$ such that $1 \le D \le \mathrm{dirichletBound}(p, d)$, $|E_i| \le \mathrm{dirichletBound}(p, d)$ for all $i$, and $p \mid (D u_i - E_i)$ for all $i$.
   ```lean
   theorem exists_simultaneous_mod_approx {p d : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) (u : Fin d → ℤ) :
       ∃ D : ℕ, 1 ≤ D ∧ D ≤ dirichletBound p d ∧
         ∃ E : Fin d → ℤ, (∀ i : Fin d, (E i).natAbs ≤ dirichletBound p d) ∧
           ∀ i : Fin d, (p : ℤ) ∣ (D : ℤ) * u i - E i
   ```

### Layer 2: `D × D` Integer `a`-Circulant Resultant Matrix (Unconditional)

4. **`cyclicResultantMatrix_dvd_det`** — For $D \ge 1$, $a, N, \theta, g \in \mathbb{Z}$, and $b : \mathrm{Fin}\; D \to \mathbb{Z}$, if $N \mid (\theta^D - a)$, $g \mid N$, and $g \mid \sum_{r=0}^{D-1} b_r \theta^r$, then $g \mid \det M_R(a, D, \mathbf{b})$.
   ```lean
   theorem cyclicResultantMatrix_dvd_det {a : ℤ} {D : ℕ} (hD : 1 ≤ D) (b : Fin D → ℤ)
       {N θ g : ℤ} (hN : N ∣ θ ^ D - a) (hgN : g ∣ N)
       (hgB : g ∣ ∑ r : Fin D, b r * θ ^ r.1) :
       g ∣ (cyclicResultantMatrix a D b).det
   ```
5. **`cyclicResultantMatrix_det_ne_zero_of_unique_padic_min`** — Let $\ell$ be prime, $a \in \mathbb{Z} \setminus \{0\}$ with $v_\ell(a) \ge 1$, and $b : \mathrm{Fin}\; D \to \mathbb{Z}$. If there exists $r^* \in \mathrm{Fin}\; D$ such that $b_{r^*} \neq 0$ and $D v_\ell(b_{r^*}) + v_\ell(a) r^* < D v_\ell(b_r) + v_\ell(a) r$ for every $r \neq r^*$ with $b_r \neq 0$, then $\det M_R(a, D, \mathbf{b}) \neq 0$.
   ```lean
   theorem cyclicResultantMatrix_det_ne_zero_of_unique_padic_min
       {ℓ : ℕ} [Fact ℓ.Prime] {a : ℤ} {D : ℕ} (b : Fin D → ℤ)
       (ha0 : a ≠ 0) (_ha_val : 1 ≤ padicValInt ℓ a)
       (rStar : Fin D) (hb_star : b rStar ≠ 0)
       (hmin : ∀ r : Fin D, r ≠ rStar → b r ≠ 0 →
         D * padicValInt ℓ (b rStar) + padicValInt ℓ a * rStar.1 <
           D * padicValInt ℓ (b r) + padicValInt ℓ a * r.1) :
       (cyclicResultantMatrix a D b).det ≠ 0
   ```
6. **`cyclicResultantMatrix_det_natAbs_bound`** — Let $U$ be a finite index set, $m : U \to \mathbb{N}$, $c : U \to \mathbb{Z}$, $a \ge 1$, $D \ge 1$, with $m(\nu) \le M_{\mathrm{span}}$ and $|c(\nu)| \le H$ for all $\nu \in U$. For the residue-bucketed vector $b_r = \sum_{\nu \in U,\, m(\nu) \bmod D = r} c(\nu) a^{\lfloor m(\nu)/D \rfloor}$, one has $|\det M_R(a, D, \mathbf{b})| \le (|U| \cdot H)^D a^{M_{\mathrm{span}}}$.
   ```lean
   theorem cyclicResultantMatrix_det_natAbs_bound
       {ι : Type*} [DecidableEq ι] (U : Finset ι) (m : ι → ℕ) (c : ι → ℤ)
       {a D H M_span : ℕ} (ha : 1 ≤ a) (hD : 1 ≤ D)
       (hm : ∀ ν ∈ U, m ν ≤ M_span)
       (hc : ∀ ν ∈ U, (c ν).natAbs ≤ H) :
       (cyclicResultantMatrix (a : ℤ) D
         (fun r : Fin D => ∑ ν ∈ U with m ν % D = r.1, c ν * (a : ℤ) ^ (m ν / D))).det.natAbs ≤
         (U.card * H) ^ D * a ^ M_span
   ```

### Layer 3: Carry-Merging Induction and Effective Subexponential GCD Bounds (Unconditional)

7. **`carryMergeHeight_le_rpow`** — For $a \ge 2$, prime $\ell$ with $v_\ell(a) = 1$, $H \ge 1$, and $k \in \mathbb{N}$, $\mathrm{carryMergeHeight}(a, \ell, H, k) \le (2H)^{(1 + \log a / \log \ell)^k}$.
   ```lean
   theorem carryMergeHeight_le_rpow {a ℓ H k : ℕ} (ha : 2 ≤ a) (hℓ : Nat.Prime ℓ)
       (hval : padicValInt ℓ (a : ℤ) = 1) (hH : 1 ≤ H) :
       (carryMergeHeight a ℓ H k : ℝ) ≤
         (2 * H : ℝ) ^ ((1 + Real.log (a : ℝ) / Real.log (ℓ : ℝ)) ^ k)
   ```
8. **`exists_collision_free_carry_merge`** — Let $a \ge 2$, $\ell$ prime with $v_\ell(a) = 1$, $p$ prime, $H \ge 1$, and $U$ a finite set with $0 < |c(\nu)| \le H$ on $U$ such that $(a^p - 1) \nmid \sum_{\nu \in U} c(\nu) a^{\mathrm{exp}(\nu)}$. Then there exist a nonempty subset $U' \subseteq U$ and coefficients $c' : \iota \to \mathbb{Z}$ such that $0 < |c'(\nu)| \le \mathrm{carryMergeHeight}(a, \ell, H, |U|-1)$ on $U'$, $\mathrm{exp}(\nu_1) - \mathrm{exp}(\nu_2) \not\equiv v_\ell(c'(\nu_2)) - v_\ell(c'(\nu_1)) \pmod p$ for all distinct $\nu_1, \nu_2 \in U'$, and $\sum_{\nu \in U'} c'(\nu) a^{\mathrm{exp}(\nu)} \equiv \sum_{\nu \in U} c(\nu) a^{\mathrm{exp}(\nu)} \pmod{a^p - 1}$.
   ```lean
   theorem exists_collision_free_carry_merge
       {ι : Type*} [DecidableEq ι] {a ℓ p H : ℕ}
       (ha : 2 ≤ a) (hℓ : Nat.Prime ℓ) (_hval : padicValInt ℓ (a : ℤ) = 1)
       (hp : Nat.Prime p) (hH : 1 ≤ H)
       (U : Finset ι) (c : ι → ℤ) (exp : ι → ℕ)
       (hc : ∀ ν ∈ U, c ν ≠ 0 ∧ (c ν).natAbs ≤ H)
       (hne : ¬ ((a : ℤ) ^ p - 1 ∣ ∑ ν ∈ U, c ν * (a : ℤ) ^ (exp ν))) :
       ∃ U' : Finset ι, U'.Nonempty ∧ U' ⊆ U ∧
         ∃ c' : ι → ℤ,
           (∀ ν ∈ U', c' ν ≠ 0 ∧ (c' ν).natAbs ≤ carryMergeHeight a ℓ H (U.card - 1)) ∧
           (∀ ν₁ ∈ U', ∀ ν₂ ∈ U', ν₁ ≠ ν₂ →
             ((exp ν₁ : ℤ) - (exp ν₂ : ℤ) : ZMod p) ≠
               ((padicValInt ℓ (c' ν₂) : ℤ) - (padicValInt ℓ (c' ν₁) : ℤ) : ZMod p)) ∧
           (∑ ν ∈ U', c' ν * (a : ℤ) ^ (exp ν)) ≡
             (∑ ν ∈ U, c ν * (a : ℤ) ^ (exp ν)) [ZMOD ((a : ℤ) ^ p - 1)]
   ```
9. **`toric_box_coprime_gcd_bound`** — Let $a \ge 2$ be **any** integer (perfect powers permitted), $\ell$ a prime dividing $a$, $p$ prime, $d \ge 1$, $H \ge 1$, and $U \subseteq \prod_{i=1}^d [0, L_i - 1]$ a nonempty finite set on which $\mathbf{n} \mapsto (\sum_{i=1}^d n_i u_i) \bmod p$ is injective. If $0 < |c(\mathbf{n})| \le H$ and $\ell \nmid c(\mathbf{n})$ for all $\mathbf{n} \in U$, then with $B = \mathrm{dirichletBound}(p, d)$,
   $$\gcd\Bigl(\sum_{\mathbf{n} \in U} c(\mathbf{n})\, a^{\sum_{i=1}^d n_i u_i},\;\; a^p - 1\Bigr) \le (|U| \cdot H)^B \cdot a^{B \sum_{i=1}^d (L_i - 1)}.$$
   ```lean
   theorem toric_box_coprime_gcd_bound
       {a ℓ p d H : ℕ} (ha : 2 ≤ a) (hℓ : Nat.Prime ℓ) (hℓa : ℓ ∣ a)
       (hp : Nat.Prime p) (hd : 1 ≤ d) (hH : 1 ≤ H)
       (U : Finset (Fin d → ℕ)) (hU : U.Nonempty) (L : Fin d → ℕ)
       (hBox : ∀ n ∈ U, ∀ i : Fin d, n i < L i)
       (c : (Fin d → ℕ) → ℤ)
       (hc : ∀ n ∈ U, c n ≠ 0 ∧ ¬ ((ℓ : ℤ) ∣ c n) ∧ (c n).natAbs ≤ H)
       (u : Fin d → ℕ)
       (hInj : ∀ n₁ ∈ U, ∀ n₂ ∈ U,
         ((∑ i : Fin d, n₁ i * u i : ℕ) : ZMod p) =
           ((∑ i : Fin d, n₂ i * u i : ℕ) : ZMod p) → n₁ = n₂) :
       Int.gcd (∑ n ∈ U, c n * (a : ℤ) ^ (∑ i : Fin d, n i * u i)) ((a : ℤ) ^ p - 1) ≤
         (U.card * H) ^ (dirichletBound p d) * a ^ (dirichletBound p d * ∑ i : Fin d, (L i - 1))
   ```
10. **`multivariate_toric_gcd_bound`** — Let $a \ge 2$ satisfy $v_\ell(a) = 1$ for a prime $\ell$, $p$ prime, $d \ge 1$, $H \ge 1$, $U \subseteq \prod_{i=1}^d [0, K_i]$ finite, $0 < |c(\boldsymbol{\nu})| \le H$ on $U$ ($\ell \mid c(\boldsymbol{\nu})$ permitted), and $u : \mathrm{Fin}\; d \to \mathbb{N}$ arbitrary (resonant orbits permitted). Whenever $(a^p - 1) \nmid \sum_{\boldsymbol{\nu} \in U} c(\boldsymbol{\nu}) a^{\sum_i \nu_i u_i}$, with $B = \mathrm{dirichletBound}(p, d)$,
    $$\gcd\Bigl(\sum_{\boldsymbol{\nu} \in U} c(\boldsymbol{\nu})\, a^{\sum_{i=1}^d \nu_i u_i},\;\; a^p - 1\Bigr) \le \bigl(|U| \cdot \mathrm{carryMergeHeight}(a, \ell, H, |U|-1)\bigr)^B \cdot a^{B \sum_{i=1}^d K_i}.$$
    ```lean
    theorem multivariate_toric_gcd_bound
        {a ℓ p d H : ℕ} (ha : 2 ≤ a) (hℓ : Nat.Prime ℓ) (hval : padicValInt ℓ (a : ℤ) = 1)
        (hp : Nat.Prime p) (hd : 1 ≤ d) (hH : 1 ≤ H)
        (U : Finset (Fin d → ℕ)) (K : Fin d → ℕ)
        (hDeg : ∀ ν ∈ U, ∀ i : Fin d, ν i ≤ K i)
        (c : (Fin d → ℕ) → ℤ) (hc : ∀ ν ∈ U, c ν ≠ 0 ∧ (c ν).natAbs ≤ H)
        (u : Fin d → ℕ)
        (hne : ¬ ((a : ℤ) ^ p - 1 ∣ ∑ ν ∈ U, c ν * (a : ℤ) ^ (∑ i : Fin d, ν i * u i))) :
        Int.gcd (∑ ν ∈ U, c ν * (a : ℤ) ^ (∑ i : Fin d, ν i * u i)) ((a : ℤ) ^ p - 1) ≤
          (U.card * carryMergeHeight a ℓ H (U.card - 1)) ^ (dirichletBound p d) *
            a ^ (dirichletBound p d * ∑ i : Fin d, K i)
    ```
11. **`moving_exp_poly_gcd_bound_coprime`** — Let $a \ge 2$ be any integer, $\ell$ a prime dividing $a$, $p$ prime, $w \ge 2$, $H \ge 1$, $0 \le u_0 < u_1 < \dots < u_{w-1} < p$, and $0 < |c_j| \le H$ with $\ell \nmid c_j$ for all $j$. With $B_{w-1} = \mathrm{dirichletBound}(p, w - 1)$,
    $$\gcd\Bigl(\sum_{j=0}^{w-1} c_j a^{u_j},\;\; a^p - 1\Bigr) \le (w H)^{B_{w-1}} \cdot a^{2 B_{w-1}}.$$
    ```lean
    theorem moving_exp_poly_gcd_bound_coprime
        {a ℓ p w H : ℕ} (ha : 2 ≤ a) (hℓ : Nat.Prime ℓ) (hℓa : ℓ ∣ a)
        (hp : Nat.Prime p) (hw : 2 ≤ w) (hH : 1 ≤ H)
        (u : Fin w → ℕ) (hu_mono : StrictMono u) (hu_lt : ∀ j : Fin w, u j < p)
        (c : Fin w → ℤ)
        (hc : ∀ j : Fin w, c j ≠ 0 ∧ ¬ ((ℓ : ℤ) ∣ c j) ∧ (c j).natAbs ≤ H) :
        Int.gcd (∑ j : Fin w, c j * (a : ℤ) ^ (u j)) ((a : ℤ) ^ p - 1) ≤
          (w * H) ^ (dirichletBound p (w - 1)) * a ^ (2 * dirichletBound p (w - 1))
    ```
12. **`moving_exp_poly_gcd_bound_general`** — Let $a \ge 2$ satisfy $v_\ell(a) = 1$ for a prime $\ell$, $p$ prime, $w \ge 2$, $H \ge 1$, $0 \le u_0 < u_1 < \dots < u_{w-1} < p$, and $0 < |c_j| \le H$ ($\ell \mid c_j$ permitted). Whenever $(a^p - 1) \nmid \sum_{j=0}^{w-1} c_j a^{u_j}$, with $B_{w-1} = \mathrm{dirichletBound}(p, w - 1)$,
    $$\gcd\Bigl(\sum_{j=0}^{w-1} c_j a^{u_j},\;\; a^p - 1\Bigr) \le \bigl(w \cdot \mathrm{carryMergeHeight}(a, \ell, H, w - 1)\bigr)^{B_{w-1}} \cdot a^{2 B_{w-1}}.$$
    ```lean
    theorem moving_exp_poly_gcd_bound_general
        {a ℓ p w H : ℕ} (ha : 2 ≤ a) (hℓ : Nat.Prime ℓ) (hval : padicValInt ℓ (a : ℤ) = 1)
        (hp : Nat.Prime p) (hw : 2 ≤ w) (hH : 1 ≤ H)
        (u : Fin w → ℕ) (hu_mono : StrictMono u) (_hu_lt : ∀ j : Fin w, u j < p)
        (c : Fin w → ℤ) (hc : ∀ j : Fin w, c j ≠ 0 ∧ (c j).natAbs ≤ H)
        (hne : ¬ ((a : ℤ) ^ p - 1 ∣ ∑ j : Fin w, c j * (a : ℤ) ^ (u j))) :
        Int.gcd (∑ j : Fin w, c j * (a : ℤ) ^ (u j)) ((a : ℤ) ^ p - 1) ≤
          (w * carryMergeHeight a ℓ H (w - 1)) ^ (dirichletBound p (w - 1)) *
            a ^ (2 * dirichletBound p (w - 1))
    ```

### Layer 4: Sharpness Counterexamples and Quadratic Lucas Dichotomy (Unconditional)

13. **`perfect_power_base_binomial_exponential_gcd`** — For any $b \ge 2$, $e \ge 2$, and prime $p \nmid e$, there exists $1 \le u_1 < p$ such that $\bigl((b^e)^p - 1\bigr) \nmid \bigl(b (b^e)^{u_1} - 1\bigr)$ while $\gcd\bigl(b(b^e)^{u_1} - 1,\; (b^e)^p - 1\bigr) \ge b^p - 1$.
    ```lean
    theorem perfect_power_base_binomial_exponential_gcd
        {b e p : ℕ} (hb : 2 ≤ b) (he : 2 ≤ e) (hp : Nat.Prime p) (hp_ndvd : ¬ p ∣ e) :
        ∃ u₁ : ℕ, 1 ≤ u₁ ∧ u₁ < p ∧
          ¬ ((b ^ e : ℤ) ^ p - 1 ∣ (b : ℤ) * (b ^ e : ℤ) ^ u₁ - 1) ∧
          b ^ p - 1 ≤ Int.gcd ((b : ℤ) * (b ^ e : ℤ) ^ u₁ - 1) ((b ^ e : ℤ) ^ p - 1)
    ```
14. **`composite_exponent_binomial_exponential_gcd`** — For any $a \ge 2$ and proper divisor $1 \le d < n$ ($d \mid n$), $\gcd(a^d - 1, a^n - 1) = a^d - 1$.
    ```lean
    theorem composite_exponent_binomial_exponential_gcd
        {a d n : ℕ} (ha : 2 ≤ a) (_hd : 1 ≤ d) (_hdn_lt : d < n) (hdn : d ∣ n) :
        Int.gcd ((a : ℤ) ^ d - 1) ((a : ℤ) ^ n - 1) = a ^ d - 1
    ```
15. **`quadNorm_mul`** — Multiplicativity of the quadratic norm $N(zw) = N(z) N(w)$ on `QuadRing P_L Q_L`.
    ```lean
    theorem quadNorm_mul (P_L Q_L : ℤ) (z w : QuadRing P_L Q_L) :
        quadNorm P_L Q_L (z * w) = quadNorm P_L Q_L z * quadNorm P_L Q_L w
    ```
16. **`quadratic_lucas_nonunit_homog_gcd_bound`** — Let $P_L, Q_L \in \mathbb{Z}$ satisfy $\gcd(P_L, Q_L) = 1$ and $|Q_L| \ge 2$, and let $\ell$ be a prime dividing $Q_L$. For any prime $p$, $w \ge 2$, $H \ge 1$, $0 \le u_0 < \dots < u_{w-1} < p$, and $0 < |c_j| \le H$ with $\ell \nmid c_j$, writing $B_{w-1} = \mathrm{dirichletBound}(p, w - 1)$,
    $$\gcd\Bigl(N\Bigl(\sum_{j=0}^{w-1} c_j \alpha^{u_j} \beta^{p - u_j}\Bigr),\;\; U_p(P_L, Q_L)\Bigr) \le (w H)^{2 B_{w-1}} \cdot \bigl(|P_L| + |Q_L|\bigr)^{6 B_{w-1}}.$$
    ```lean
    theorem quadratic_lucas_nonunit_homog_gcd_bound
        {P_L Q_L : ℤ} (hcop_PQ : IsCoprime P_L Q_L) (hQ : 2 ≤ Q_L.natAbs)
        {ℓ p w H : ℕ} (hℓ : Nat.Prime ℓ) (hℓQ : (ℓ : ℤ) ∣ Q_L)
        (hp : Nat.Prime p) (hw : 2 ≤ w) (hH : 1 ≤ H)
        (u : Fin w → ℕ) (hu_mono : StrictMono u) (hu_lt : ∀ j : Fin w, u j < p)
        (c : Fin w → ℤ) (hc : ∀ j : Fin w, c j ≠ 0 ∧ ¬ ((ℓ : ℤ) ∣ c j) ∧ (c j).natAbs ≤ H) :
        Int.gcd
            (quadNorm P_L Q_L
              (∑ j : Fin w, (c j : QuadRing P_L Q_L) *
                quadAlpha P_L Q_L ^ (u j) * quadBeta P_L Q_L ^ (p - u j)))
            (lucasU P_L Q_L p) ≤
          (w * H) ^ (2 * dirichletBound p (w - 1)) *
            (P_L.natAbs + Q_L.natAbs) ^ (6 * dirichletBound p (w - 1))
    ```
17. **`quadratic_lucas_unit_torus_exponential_breakdown`** — On the unit torus $(P_L, Q_L) = (7, 1)$, for every prime $p \ge 7$ there exist $0 \le u_0 < u_1 < u_2 < u_3 < p$ and nonzero $c_0, c_1, c_2, c_3 \in \mathbb{Z}$ with $|c_j| \le 8$ such that $\Sigma := \sum_{j=0}^3 c_j \alpha^{u_j} \beta^{p - u_j} \in \mathrm{QuadRing}\; 7\; 1$ satisfies $0 < |\psi_1(\Sigma)| < |\psi_1(\alpha^p - \beta^p)|$, $(\alpha^p - \beta^p) \nmid \Sigma$, and $F_{2p} \mid \gcd\bigl(N(\Sigma), U_p(7, 1)\bigr)$.
    ```lean
    theorem quadratic_lucas_unit_torus_exponential_breakdown
        {p : ℕ} (hp : Nat.Prime p) (hp7 : 7 ≤ p) :
        ∃ (u : Fin 4 → ℕ) (c : Fin 4 → ℤ),
          StrictMono u ∧ (∀ j : Fin 4, u j < p) ∧
          (∀ j : Fin 4, c j ≠ 0 ∧ (c j).natAbs ≤ 8) ∧
          let sigmaVal : QuadRing 7 1 :=
            ∑ j : Fin 4, (c j : QuadRing 7 1) * quadAlpha 7 1 ^ (u j) * quadBeta 7 1 ^ (p - u j)
          0 < |quadEmbed71 sigmaVal| ∧
          |quadEmbed71 sigmaVal| < |quadEmbed71 (quadAlpha 7 1 ^ p - quadBeta 7 1 ^ p)| ∧
          ¬ (quadAlpha 7 1 ^ p - quadBeta 7 1 ^ p ∣ sigmaVal) ∧
          (Nat.fib (2 * p) : ℤ) ∣ Int.gcd (quadNorm 7 1 sigmaVal) (lucasU 7 1 p)
    ```

### Layer 5: Base-10 Repunit Specialization (Unconditional)

18. **`base_ten_repunit_eliminates_arbitrary_weight_collisions`** — For any prime $p$, $w \ge 2$, $H \ge 1$, $0 \le u_0 < \dots < u_{w-1} < p$, and nonzero integers $|c_j| \le H$ (including $5 \mid c_j$), if $(10^p - 1) \nmid \sum_{j=0}^{w-1} c_j 10^{u_j}$, then with $B_{w-1} = \mathrm{dirichletBound}(p, w - 1)$,
    $$\gcd\Bigl(\sum_{j=0}^{w-1} c_j 10^{u_j},\;\; \frac{10^p - 1}{9}\Bigr) \le \bigl(w \cdot \mathrm{carryMergeHeight}(10, 5, H, w - 1)\bigr)^{B_{w-1}} \cdot 10^{2 B_{w-1}}.$$
    ```lean
    theorem base_ten_repunit_eliminates_arbitrary_weight_collisions
        {p w H : ℕ} (hp : Nat.Prime p) (hw : 2 ≤ w) (hH : 1 ≤ H)
        (u : Fin w → ℕ) (hu_mono : StrictMono u) (hu_lt : ∀ j : Fin w, u j < p)
        (c : Fin w → ℤ) (hc : ∀ j : Fin w, c j ≠ 0 ∧ (c j).natAbs ≤ H)
        (hne : ¬ ((10 : ℤ) ^ p - 1 ∣ ∑ j : Fin w, c j * (10 : ℤ) ^ (u j))) :
        Int.gcd (∑ j : Fin w, c j * (10 : ℤ) ^ (u j)) (((10 : ℤ) ^ p - 1) / 9) ≤
          (w * carryMergeHeight 10 5 H (w - 1)) ^ (dirichletBound p (w - 1)) *
            10 ^ (2 * dirichletBound p (w - 1))
    ```

---

## License

Built on [`leanprover-community/mathlib4`](https://github.com/leanprover-community/mathlib4) (`v4.36.0`). Released under the [Apache-2.0 License](LICENSE).
