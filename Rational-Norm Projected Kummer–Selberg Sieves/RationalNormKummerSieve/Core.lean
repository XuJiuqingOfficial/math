/-
Copyright (c) 2026 Yanze Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yanze Zhang
-/
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Nat.Totient
import Mathlib.Basic.Complex.Basic


/-!
# RationalNormKummerSieve.Core

Standalone mechanized Lean 4.36.0 + Mathlib v4.36.0 library implementing the discrete, algebraic,
combinatorial, and extremal Selberg Λ²-sieve framework for rational-norm projected Kummer–Hecke
sieving on pre-cyclotomic shifted primes q = 2kp + 1 (m ∣ 2k):

1. **Layer 1**: Extremal closure of Mathlib.NumberTheory.SelbergSieve (selbergGainSum,
   selbergOptWeights, mainSum = (selbergGainSum s)⁻¹, |selbergOptWeights s d| ≤ 1,
   and the level-truncated 3 ^ ω(d) fundamental upper bound);
2. **Layer 2**: Local stem-field {m, 0} root-count dichotomy in ZMod q and primitive-root
   Kummer character orthogonality;
3. **Layer 3**: Unconditional rational-norm Kummer–Selberg exchange upper bound;
4. **Layer 4**: Blind-spot-free Heath-Brown Type-I / Type-II factor interval dichotomy (D^3 ≤ X),
   rational-norm distribution exponent balance, and uniform < 2 flattening of odd-prime
   singular-series spikes;
5. **Layer 5**: Zero-custom-axiom master closure theorems taking the analytic dispersion remainder
   bound as an explicit Prop hypothesis RationalNormHeckeDispersionSpec.
-/

namespace RationalNormKummerSieve

open scoped ArithmeticFunction.Moebius

open Finset Real Nat ArithmeticFunction

/-! ## Layer 1: Completing Mathlib `SelbergSieve` Extremal Weights & Level Bound -/

/-- The finite set of squarefree divisors `l ∣ s.prodPrimes` satisfying `l ^ 2 ≤ s.level`. -/
noncomputable def levelDivisors (s : SelbergSieve) : Finset ℕ :=
  (Nat.divisors s.prodPrimes).filter (fun l => ((l : ℝ) ^ 2) ≤ s.level)

/-- The Selberg gain sum `G(s) = ∑_{l ∣ P, l^2 ≤ y} g(l)`. -/
noncomputable def selbergGainSum (s : SelbergSieve) : ℝ :=
  ∑ l ∈ levelDivisors s, s.selbergTerms l

/-- The optimal Selberg sieve weights `w_d` supported on `levelDivisors s`. -/
noncomputable def selbergOptWeights (s : SelbergSieve) (d : ℕ) : ℝ :=
  if d ∈ levelDivisors s then
    ((μ d : ℝ) / (s.nu d * selbergGainSum s)) *
      ∑ l ∈ levelDivisors s, (if d ∣ l then s.selbergTerms l else 0)
  else 0

lemma one_mem_levelDivisors (s : SelbergSieve) : 1 ∈ levelDivisors s := by
  rw [levelDivisors, mem_filter, Nat.mem_divisors]
  refine ⟨⟨one_dvd _, BoundingSieve.prodPrimes_ne_zero⟩, ?_⟩
  simpa using s.one_le_level

lemma dvd_prodPrimes_of_mem_levelDivisors {s : SelbergSieve} {l : ℕ}
    (hl : l ∈ levelDivisors s) : l ∣ s.prodPrimes := by
  rw [levelDivisors, mem_filter, Nat.mem_divisors] at hl
  exact hl.1.1

lemma squarefree_of_mem_levelDivisors {s : SelbergSieve} {l : ℕ}
    (hl : l ∈ levelDivisors s) : Squarefree l :=
  BoundingSieve.squarefree_of_dvd_prodPrimes (dvd_prodPrimes_of_mem_levelDivisors hl)

lemma mem_levelDivisors_of_dvd {s : SelbergSieve} {d l : ℕ}
    (hd : d ∣ l) (hl : l ∈ levelDivisors s) : d ∈ levelDivisors s := by
  have hl_dvd : l ∣ s.prodPrimes := dvd_prodPrimes_of_mem_levelDivisors hl
  have hl_pos : 0 < l := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero BoundingSieve.prodPrimes_ne_zero hl_dvd)
  have hd_le : d ≤ l := Nat.le_of_dvd hl_pos hd
  rw [levelDivisors, mem_filter] at hl ⊢
  refine ⟨Nat.mem_divisors.mpr ⟨hd.trans hl_dvd, BoundingSieve.prodPrimes_ne_zero⟩, ?_⟩
  have hcast : (d : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hd_le
  nlinarith [hl.2, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

/-- Theorem 1a: `selbergGainSum s ≥ 1` unconditionally for every `SelbergSieve`. -/
theorem selbergGainSum_ge_one (s : SelbergSieve) : 1 ≤ selbergGainSum s := by
  have h1 : 1 ∈ levelDivisors s := one_mem_levelDivisors s
  have hnonneg : ∀ l ∈ levelDivisors s, 0 ≤ s.selbergTerms l := by
    intro l hl
    exact (BoundingSieve.selbergTerms_pos (dvd_prodPrimes_of_mem_levelDivisors hl)).le
  have hterm1 : s.selbergTerms 1 = 1 :=
    BoundingSieve.selbergTerms_isMultiplicative.map_one
  calc
    (1 : ℝ) = s.selbergTerms 1 := hterm1.symm
    _ ≤ ∑ l ∈ levelDivisors s, s.selbergTerms l :=
      Finset.single_le_sum hnonneg h1
    _ = selbergGainSum s := rfl

/-- Theorem 1b: `0 < selbergGainSum s` unconditionally for every `SelbergSieve`. -/
theorem selbergGainSum_pos (s : SelbergSieve) : 0 < selbergGainSum s :=
  lt_of_lt_of_le zero_lt_one (selbergGainSum_ge_one s)

/-- Theorem 2a: `selbergOptWeights s 1 = 1` and its support is contained in `levelDivisors s`. -/
theorem selbergOptWeights_one_and_support (s : SelbergSieve) :
    selbergOptWeights s 1 = 1 ∧ ∀ d, d ∉ levelDivisors s → selbergOptWeights s d = 0 := by
  constructor
  · have h1 : 1 ∈ levelDivisors s := one_mem_levelDivisors s
    have hG_ne : selbergGainSum s ≠ 0 := (selbergGainSum_pos s).ne'
    have hnu1 : s.nu 1 = 1 := s.nu_mult.map_one
    have hsum1 : (∑ l ∈ levelDivisors s, if 1 ∣ l then s.selbergTerms l else 0) =
        selbergGainSum s := by
      rw [selbergGainSum]
      refine Finset.sum_congr rfl ?_
      intro l _
      simp
    simp only [selbergOptWeights, h1, ↓reduceIte, ArithmeticFunction.moebius_apply_one,
      Int.cast_one, hnu1, one_mul, hsum1]
    field_simp [hG_ne]
  · intro d hd
    simp [selbergOptWeights, hd]

/-- Theorem 2b: `lambdaSquared (selbergOptWeights s)` is an upper Möbius sieve. -/
theorem upperMoebius_lambdaSquared_selbergOptWeights (s : SelbergSieve) :
    BoundingSieve.IsUpperMoebius (BoundingSieve.lambdaSquared (selbergOptWeights s)) :=
  BoundingSieve.upperMoebius_lambdaSquared (selbergOptWeights s)
    (selbergOptWeights_one_and_support s).1

private lemma sum_divisors_moebius_real (n : ℕ) :
    (∑ c ∈ n.divisors, (μ c : ℝ)) = if n = 1 then (1 : ℝ) else 0 := by
  have h : (∑ c ∈ n.divisors, μ c) = if n = 1 then 1 else 0 := by
    have hmul := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply] at hmul
    simpa [ArithmeticFunction.one_apply] using hmul
  have hcast := congrArg (fun z : ℤ => (z : ℝ)) h
  push_cast at hcast
  simpa using hcast

private lemma sum_divisors_nu_mul_selbergOptWeights (s : SelbergSieve) {l : ℕ}
    (hl : l ∈ Nat.divisors s.prodPrimes) :
    (∑ d ∈ Nat.divisors s.prodPrimes, if l ∣ d then s.nu d * selbergOptWeights s d else 0) =
      if l ∈ levelDivisors s then (μ l : ℝ) * s.selbergTerms l / selbergGainSum s else 0 := by
  have hl_dvdP : l ∣ s.prodPrimes := (Nat.mem_divisors.mp hl).1
  have hl_pos : 0 < l := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero BoundingSieve.prodPrimes_ne_zero hl_dvdP)
  have hG_ne : selbergGainSum s ≠ 0 := (selbergGainSum_pos s).ne'
  have hrewrite :
      (∑ d ∈ Nat.divisors s.prodPrimes, if l ∣ d then s.nu d * selbergOptWeights s d else 0) =
      (selbergGainSum s)⁻¹ *
        ∑ k ∈ levelDivisors s, s.selbergTerms k *
          (∑ d ∈ levelDivisors s, if l ∣ d ∧ d ∣ k then (μ d : ℝ) else 0) := by
    calc
      (∑ d ∈ Nat.divisors s.prodPrimes, if l ∣ d then s.nu d * selbergOptWeights s d else 0)
          = ∑ d ∈ levelDivisors s, if l ∣ d then s.nu d * selbergOptWeights s d else 0 := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) ?_
            intro d _ hdn
            simp [(selbergOptWeights_one_and_support s).2 d hdn]
      _ = ∑ d ∈ levelDivisors s,
            (selbergGainSum s)⁻¹ *
              (∑ k ∈ levelDivisors s, if l ∣ d ∧ d ∣ k then (μ d : ℝ) * s.selbergTerms k else 0) := by
            refine Finset.sum_congr rfl ?_
            intro d hd
            have hd_dvdP : d ∣ s.prodPrimes := dvd_prodPrimes_of_mem_levelDivisors hd
            have hnu_ne : s.nu d ≠ 0 := BoundingSieve.nu_ne_zero hd_dvdP
            simp only [selbergOptWeights, hd, ↓reduceIte]
            by_cases hld : l ∣ d
            · rw [ite_eq_left hld]
              simp_rw [hld, true_and, Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro k _
              split_ifs
              · field_simp [hnu_ne, hG_ne]
              · simp
            · rw [ite_eq_right hld]
              symm
              rw [Finset.mul_sum]
              refine Finset.sum_eq_zero ?_
              intro k _
              simp [hld]
      _ = (selbergGainSum s)⁻¹ *
            ∑ d ∈ levelDivisors s,
              ∑ k ∈ levelDivisors s, if l ∣ d ∧ d ∣ k then (μ d : ℝ) * s.selbergTerms k else 0 := by
            rw [← Finset.mul_sum]
      _ = (selbergGainSum s)⁻¹ *
            ∑ k ∈ levelDivisors s,
              ∑ d ∈ levelDivisors s, if l ∣ d ∧ d ∣ k then (μ d : ℝ) * s.selbergTerms k else 0 := by
            rw [Finset.sum_comm]
      _ = (selbergGainSum s)⁻¹ *
            ∑ k ∈ levelDivisors s, s.selbergTerms k *
              (∑ d ∈ levelDivisors s, if l ∣ d ∧ d ∣ k then (μ d : ℝ) else 0) := by
            congr 1
            refine Finset.sum_congr rfl ?_
            intro k _
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro d _
            split_ifs <;> ring
  rw [hrewrite]
  have hinner : ∀ k ∈ levelDivisors s,
      (∑ d ∈ levelDivisors s, if l ∣ d ∧ d ∣ k then (μ d : ℝ) else 0) =
        if k = l then (μ l : ℝ) else 0 := by
    intro k hk
    by_cases hlk : l ∣ k
    · have hk_sq : Squarefree k := squarefree_of_mem_levelDivisors hk
      have hk_pos : 0 < k := Nat.pos_of_ne_zero hk_sq.ne_zero
      have hbi :
          (∑ d ∈ levelDivisors s, if l ∣ d ∧ d ∣ k then (μ d : ℝ) else 0) =
            (μ l : ℝ) * ∑ c ∈ (k / l).divisors, (μ c : ℝ) := by
        rw [← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_nbij' (fun d => d / l) (fun c => l * c) ?_ ?_ ?_ ?_ ?_
        · intro d hd
          rw [Finset.mem_filter] at hd
          rw [Nat.mem_divisors]
          refine ⟨?_, (Nat.div_pos (Nat.le_of_dvd hk_pos hlk) hl_pos).ne'⟩
          rcases hd.2.2 with ⟨c', hc'⟩
          rcases hd.2.1 with ⟨c'', hc''⟩
          rw [hc''] at hc'
          have hk_mul : l * (c'' * c') = k := by rw [← mul_assoc]; exact hc'.symm
          have hk_div : k / l = c'' * c' := by
            rw [← hk_mul, Nat.mul_div_cancel_left _ hl_pos]
          rw [hk_div, hc'', Nat.mul_div_cancel_left _ hl_pos]
          exact ⟨c', rfl⟩
        · intro c hc
          rw [Nat.mem_divisors] at hc
          rw [Finset.mem_filter]
          have hlc_dvd_k : l * c ∣ k := by
            rcases hc.1 with ⟨t, ht⟩
            refine ⟨t, ?_⟩
            calc
              k = l * (k / l) := (Nat.mul_div_cancel' hlk).symm
              _ = l * (c * t) := by rw [ht]
              _ = l * c * t := by ring
          exact ⟨mem_levelDivisors_of_dvd hlc_dvd_k hk, dvd_mul_right l c, hlc_dvd_k⟩
        · intro d hd
          rw [Finset.mem_filter] at hd
          exact Nat.mul_div_cancel' hd.2.1
        · intro c _
          exact Nat.mul_div_cancel_left c hl_pos
        · intro d hd
          rw [Finset.mem_filter] at hd
          have hd_eq : l * (d / l) = d := Nat.mul_div_cancel' hd.2.1
          have hsq_d : Squarefree (l * (d / l)) := hd_eq.symm ▸ squarefree_of_mem_levelDivisors hd.1
          have hcop : Nat.Coprime l (d / l) := (Nat.squarefree_mul_iff.mp hsq_d).1
          have hmul_mu := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
          rw [hd_eq] at hmul_mu
          rw [hmul_mu]
          push_cast
          rfl
      rw [hbi, sum_divisors_moebius_real (k / l)]
      have hdiv_one : (k / l = 1) ↔ (k = l) := by
        constructor
        · intro h1
          calc
            k = l * (k / l) := (Nat.mul_div_cancel' hlk).symm
            _ = l * 1 := by rw [h1]
            _ = l := mul_one l
        · intro heq
          subst heq
          exact Nat.div_self hl_pos
      simp only [hdiv_one]
      split_ifs <;> ring
    · have hne : k ≠ l := by
        intro heq
        subst heq
        exact hlk dvd_rfl
      rw [ite_eq_right hne]
      refine Finset.sum_eq_zero ?_
      intro d _
      split_ifs with h
      · exact False.elim (hlk (h.1.trans h.2))
      · rfl
  have hsum_k :
      (∑ k ∈ levelDivisors s, s.selbergTerms k *
        (∑ d ∈ levelDivisors s, if l ∣ d ∧ d ∣ k then (μ d : ℝ) else 0)) =
      if l ∈ levelDivisors s then (μ l : ℝ) * s.selbergTerms l else 0 := by
    calc
      (∑ k ∈ levelDivisors s, s.selbergTerms k *
          (∑ d ∈ levelDivisors s, if l ∣ d ∧ d ∣ k then (μ d : ℝ) else 0))
          = ∑ k ∈ levelDivisors s, s.selbergTerms k * (if k = l then (μ l : ℝ) else 0) := by
            refine Finset.sum_congr rfl ?_
            intro k hk
            rw [hinner k hk]
      _ = ∑ k ∈ levelDivisors s, if k = l then (μ l : ℝ) * s.selbergTerms l else 0 := by
            refine Finset.sum_congr rfl ?_
            intro k _
            split_ifs with h
            · subst h; ring
            · ring
      _ = if l ∈ levelDivisors s then (μ l : ℝ) * s.selbergTerms l else 0 := by
            rw [Finset.sum_ite_eq']
  rw [hsum_k]
  split_ifs <;> ring

/-- Theorem 3: `s.mainSum (lambdaSquared (selbergOptWeights s)) = (selbergGainSum s)⁻¹`. -/
theorem selberg_mainSum_optWeights_eq_inv_gainSum (s : SelbergSieve) :
    s.mainSum (BoundingSieve.lambdaSquared (selbergOptWeights s)) = (selbergGainSum s)⁻¹ := by
  rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have hG_ne : selbergGainSum s ≠ 0 := (selbergGainSum_pos s).ne'
  calc
    ∑ l ∈ Nat.divisors s.prodPrimes,
        (s.selbergTerms l)⁻¹ *
          (∑ d ∈ Nat.divisors s.prodPrimes, if l ∣ d then s.nu d * selbergOptWeights s d else 0) ^ 2
        = ∑ l ∈ Nat.divisors s.prodPrimes,
            (s.selbergTerms l)⁻¹ *
              (if l ∈ levelDivisors s then (μ l : ℝ) * s.selbergTerms l / selbergGainSum s else 0) ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro l hl
          rw [sum_divisors_nu_mul_selbergOptWeights s hl]
    _ = ∑ l ∈ Nat.divisors s.prodPrimes,
          if l ∈ levelDivisors s then
            (s.selbergTerms l)⁻¹ * ((μ l : ℝ) * s.selbergTerms l / selbergGainSum s) ^ 2
          else 0 := by
          refine Finset.sum_congr rfl ?_
          intro l _
          split_ifs with hl
          · rfl
          · simp
    _ = ∑ l ∈ levelDivisors s,
          (s.selbergTerms l)⁻¹ * ((μ l : ℝ) * s.selbergTerms l / selbergGainSum s) ^ 2 := by
          rw [levelDivisors, Finset.sum_filter]
          refine Finset.sum_congr rfl ?_
          intro l hl
          simp [hl]
    _ = ∑ l ∈ levelDivisors s, s.selbergTerms l * ((selbergGainSum s) ^ 2)⁻¹ := by
          refine Finset.sum_congr rfl ?_
          intro l hl
          have hl_dvd : l ∣ s.prodPrimes := dvd_prodPrimes_of_mem_levelDivisors hl
          have hg_ne : s.selbergTerms l ≠ 0 := (BoundingSieve.selbergTerms_pos hl_dvd).ne'
          have hsq : Squarefree l := squarefree_of_mem_levelDivisors hl
          have hmu_sq : (μ l : ℝ) ^ 2 = 1 := by
            have h1 := congrArg (fun z : ℤ => (z : ℝ)) (ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq)
            push_cast at h1
            exact h1
          calc
            (s.selbergTerms l)⁻¹ * ((μ l : ℝ) * s.selbergTerms l / selbergGainSum s) ^ 2
                = (s.selbergTerms l)⁻¹ * ((μ l : ℝ) ^ 2 * (s.selbergTerms l) ^ 2 * ((selbergGainSum s) ^ 2)⁻¹) := by
                  ring
            _ = (s.selbergTerms l)⁻¹ * (1 * (s.selbergTerms l) ^ 2 * ((selbergGainSum s) ^ 2)⁻¹) := by
                  rw [hmu_sq]
            _ = s.selbergTerms l * ((selbergGainSum s) ^ 2)⁻¹ := by
                  field_simp [hg_ne]
    _ = selbergGainSum s * ((selbergGainSum s) ^ 2)⁻¹ := by
          rw [← Finset.sum_mul, selbergGainSum]
    _ = (selbergGainSum s)⁻¹ := by
          field_simp [hG_ne]

/-- Theorem 4: Uniform boundedness of optimal Selberg weights: `|selbergOptWeights s d| ≤ 1`. -/
theorem abs_selbergOptWeights_le_one (s : SelbergSieve) (d : ℕ) :
    |selbergOptWeights s d| ≤ 1 := by
  by_cases hd : d ∈ levelDivisors s
  · have hd_dvd : d ∣ s.prodPrimes := dvd_prodPrimes_of_mem_levelDivisors hd
    have hd_sq : Squarefree d := squarefree_of_mem_levelDivisors hd
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_sq.ne_zero
    have hnu_pos : 0 < s.nu d := BoundingSieve.nu_pos_of_dvd_prodPrimes hd_dvd
    have hG_pos : 0 < selbergGainSum s := selbergGainSum_pos s
    have hsum_nonneg : 0 ≤ ∑ l ∈ levelDivisors s, if d ∣ l then s.selbergTerms l else 0 := by
      refine Finset.sum_nonneg ?_
      intro l hl
      split_ifs
      · exact (BoundingSieve.selbergTerms_pos (dvd_prodPrimes_of_mem_levelDivisors hl)).le
      · exact le_rfl
    have habs_mu : |(μ d : ℝ)| ≤ 1 := by
      have h1 : |(μ d : ℤ)| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
      have h2 := Int.cast_le (R := ℝ).mpr h1
      simpa using h2
    have habs_eq :
        |selbergOptWeights s d| =
          |(μ d : ℝ)| * (selbergGainSum s)⁻¹ *
            ((s.nu d)⁻¹ * ∑ l ∈ levelDivisors s, if d ∣ l then s.selbergTerms l else 0) := by
      simp only [selbergOptWeights, hd, ↓reduceIte, abs_mul, abs_div]
      rw [abs_of_pos hnu_pos, abs_of_pos hG_pos, abs_of_nonneg hsum_nonneg]
      ring
    have h_inner_eq :
        (s.nu d)⁻¹ * ∑ l ∈ levelDivisors s, (if d ∣ l then s.selbergTerms l else 0) =
          ∑ p ∈ d.divisors ×ˢ (levelDivisors s).filter (fun l => d ∣ l),
            s.selbergTerms (p.1 * (p.2 / d)) := by
      have hgd :
          (s.nu d)⁻¹ * s.selbergTerms d = ∑ c ∈ d.divisors, s.selbergTerms c := by
        have hsum := BoundingSieve.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hd_dvd
        rw [← Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd BoundingSieve.prodPrimes_ne_zero hd_dvd] at hsum
        linarith [mul_comm (s.selbergTerms d) (s.nu d)⁻¹]
      rw [← Finset.sum_filter]
      calc
        (s.nu d)⁻¹ * ∑ l ∈ (levelDivisors s).filter (fun l => d ∣ l), s.selbergTerms l
            = (s.nu d)⁻¹ * ∑ l ∈ (levelDivisors s).filter (fun l => d ∣ l),
                s.selbergTerms d * s.selbergTerms (l / d) := by
              congr 1
              refine Finset.sum_congr rfl ?_
              intro l hl
              rw [Finset.mem_filter] at hl
              have hl_sq : Squarefree l := squarefree_of_mem_levelDivisors hl.1
              have hld_eq : d * (l / d) = l := Nat.mul_div_cancel' hl.2
              have hcop : Nat.Coprime d (l / d) := (Nat.squarefree_mul_iff.mp (hld_eq.symm ▸ hl_sq)).1
              rw [← hld_eq, BoundingSieve.selbergTerms_isMultiplicative.map_mul_of_coprime hcop, hld_eq]
        _ = ((s.nu d)⁻¹ * s.selbergTerms d) *
              ∑ l ∈ (levelDivisors s).filter (fun l => d ∣ l), s.selbergTerms (l / d) := by
              rw [← Finset.mul_sum]
              ring
        _ = (∑ c ∈ d.divisors, s.selbergTerms c) *
              ∑ l ∈ (levelDivisors s).filter (fun l => d ∣ l), s.selbergTerms (l / d) := by
              rw [hgd]
        _ = ∑ c ∈ d.divisors, ∑ l ∈ (levelDivisors s).filter (fun l => d ∣ l),
              s.selbergTerms c * s.selbergTerms (l / d) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl ?_
              intro c _
              rw [Finset.mul_sum]
        _ = ∑ p ∈ d.divisors ×ˢ (levelDivisors s).filter (fun l => d ∣ l),
              s.selbergTerms p.1 * s.selbergTerms (p.2 / d) := by
              rw [Finset.sum_product]
        _ = ∑ p ∈ d.divisors ×ˢ (levelDivisors s).filter (fun l => d ∣ l),
              s.selbergTerms (p.1 * (p.2 / d)) := by
              refine Finset.sum_congr rfl ?_
              intro p hp
              rw [Finset.mem_product, Nat.mem_divisors, Finset.mem_filter] at hp
              have hl_sq : Squarefree p.2 := squarefree_of_mem_levelDivisors hp.2.1
              have hcop_d : Nat.Coprime d (p.2 / d) :=
                (Nat.squarefree_mul_iff.mp ((Nat.mul_div_cancel' hp.2.2).symm ▸ hl_sq)).1
              have hcop_c : Nat.Coprime p.1 (p.2 / d) := hcop_d.coprime_dvd_left hp.1.1
              exact (BoundingSieve.selbergTerms_isMultiplicative.map_mul_of_coprime hcop_c).symm
    have h_inj :
        Set.InjOn (fun p : ℕ × ℕ => p.1 * (p.2 / d))
          (↑(d.divisors ×ˢ (levelDivisors s).filter (fun l => d ∣ l)) : Set (ℕ × ℕ)) := by
      intro p1 hp1 p2 hp2 heq
      dsimp only at heq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Nat.mem_divisors,
        Finset.mem_filter] at hp1 hp2
      have hsq1 : Squarefree p1.2 := squarefree_of_mem_levelDivisors hp1.2.1
      have hsq2 : Squarefree p2.2 := squarefree_of_mem_levelDivisors hp2.2.1
      have hcop_d1 : Nat.Coprime d (p1.2 / d) :=
        (Nat.squarefree_mul_iff.mp ((Nat.mul_div_cancel' hp1.2.2).symm ▸ hsq1)).1
      have hcop_d2 : Nat.Coprime d (p2.2 / d) :=
        (Nat.squarefree_mul_iff.mp ((Nat.mul_div_cancel' hp2.2.2).symm ▸ hsq2)).1
      have hc1_eq : p1.1 = Nat.gcd (p1.1 * (p1.2 / d)) d := by
        have hcop_c1 : Nat.Coprime (p1.2 / d) d := hcop_d1.symm
        rw [mul_comm, Nat.Coprime.gcd_mul_left_cancel p1.1 hcop_c1,
          Nat.gcd_eq_left hp1.1.1]
      have hc2_eq : p2.1 = Nat.gcd (p2.1 * (p2.2 / d)) d := by
        have hcop_c2 : Nat.Coprime (p2.2 / d) d := hcop_d2.symm
        rw [mul_comm, Nat.Coprime.gcd_mul_left_cancel p2.1 hcop_c2,
          Nat.gcd_eq_left hp2.1.1]
      have hc_eq : p1.1 = p2.1 := by rw [hc1_eq, heq, ← hc2_eq]
      have hc1_pos : 0 < p1.1 :=
        Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hd_pos.ne' hp1.1.1)
      have hr_eq : p1.2 / d = p2.2 / d := by
        have heq' : p1.1 * (p1.2 / d) = p1.1 * (p2.2 / d) := by
          calc
            p1.1 * (p1.2 / d) = p2.1 * (p2.2 / d) := heq
            _ = p1.1 * (p2.2 / d) := by rw [hc_eq]
        exact Nat.mul_left_cancel hc1_pos heq'
      have hl_eq : p1.2 = p2.2 := by
        rw [← Nat.mul_div_cancel' hp1.2.2, hr_eq, Nat.mul_div_cancel' hp2.2.2]
      exact Prod.ext hc_eq hl_eq
    have h_maps :
        (d.divisors ×ˢ (levelDivisors s).filter (fun l => d ∣ l)).image
            (fun p : ℕ × ℕ => p.1 * (p.2 / d)) ⊆ levelDivisors s := by
      rw [Finset.image_subset_iff]
      intro p hp
      simp only [Finset.mem_product, Nat.mem_divisors, Finset.mem_filter] at hp
      have hdiv_l : p.1 * (p.2 / d) ∣ p.2 := by
        calc
          p.1 * (p.2 / d) ∣ d * (p.2 / d) := Nat.mul_dvd_mul_right hp.1.1 (p.2 / d)
          _ = p.2 := Nat.mul_div_cancel' hp.2.2
      exact mem_levelDivisors_of_dvd hdiv_l hp.2.1
    have h_le_gain :
        (s.nu d)⁻¹ * ∑ l ∈ levelDivisors s, (if d ∣ l then s.selbergTerms l else 0) ≤
          selbergGainSum s := by
      rw [h_inner_eq, selbergGainSum]
      refine Finset.sum_le_sum_of_injOn (fun p => p.1 * (p.2 / d)) h_inj h_maps ?_ ?_
      · intro p _
        exact le_rfl
      · intro l hl _
        exact (BoundingSieve.selbergTerms_pos (dvd_prodPrimes_of_mem_levelDivisors hl)).le
    rw [habs_eq]
    calc
      |(μ d : ℝ)| * (selbergGainSum s)⁻¹ *
          ((s.nu d)⁻¹ * ∑ l ∈ levelDivisors s, if d ∣ l then s.selbergTerms l else 0)
          ≤ 1 * (selbergGainSum s)⁻¹ * selbergGainSum s := by
            gcongr
      _ = 1 := by field_simp [hG_pos.ne']
  · simp [(selbergOptWeights_one_and_support s).2 d hd]

private lemma card_lcm_pairs_le_three_pow {d : ℕ} (hd : Squarefree d) :
    (((d.divisors ×ˢ d.divisors).filter (fun p => d = p.1.lcm p.2)).card : ℝ) ≤
      (3 : ℝ) ^ d.primeFactors.card := by
  classical
  let S := (d.divisors ×ˢ d.divisors).filter (fun p => d = p.1.lcm p.2)
  let f : ℕ × ℕ → d.primeFactors → Fin 3 := fun p q =>
    if (q : ℕ) ∣ p.1 then (if (q : ℕ) ∣ p.2 then 2 else 0) else 1
  have hinj : Set.InjOn f (S : Set (ℕ × ℕ)) := by
    intro p1 hp1 p2 hp2 hfeq
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Nat.mem_divisors] at hp1 hp2
    have hdvd1 : ∀ q ∈ d.primeFactors, (q : ℕ) ∣ p1.1 ↔ (q : ℕ) ∣ p2.1 := by
      intro q hq
      have hq_fun := congrFun hfeq ⟨q, hq⟩
      dsimp only [f] at hq_fun
      by_cases h1 : q ∣ p1.1 <;> by_cases h2 : q ∣ p2.1 <;> simp [h1, h2] at hq_fun ⊢
      · split_ifs at hq_fun <;> simp_all
      · split_ifs at hq_fun <;> simp_all
    have hdvd2 : ∀ q ∈ d.primeFactors, (q : ℕ) ∣ p1.2 ↔ (q : ℕ) ∣ p2.2 := by
      intro q hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hqd : q ∣ d := Nat.dvd_of_mem_primeFactors hq
      have hq_fun := congrFun hfeq ⟨q, hq⟩
      dsimp only [f] at hq_fun
      by_cases ha1 : q ∣ p1.1 <;> by_cases ha2 : q ∣ p2.1
      · simp [ha1, ha2] at hq_fun
        by_cases hb1 : q ∣ p1.2 <;> by_cases hb2 : q ∣ p2.2 <;> simp [hb1, hb2] at hq_fun ⊢
      · exfalso
        simp [ha1, ha2] at hq_fun
        split_ifs at hq_fun <;> simp at hq_fun
      · exfalso
        simp [ha1, ha2] at hq_fun
        split_ifs at hq_fun <;> simp at hq_fun
      · have hq_lcm1 : q ∣ p1.1.lcm p1.2 := hp1.2 ▸ hqd
        have hq_lcm2 : q ∣ p2.1.lcm p2.2 := hp2.2 ▸ hqd
        have h1' : q ∣ p1.1 ∨ q ∣ p1.2 :=
          hqp.dvd_mul.mp (hq_lcm1.trans (Nat.lcm_dvd_mul p1.1 p1.2))
        have h2' : q ∣ p2.1 ∨ q ∣ p2.2 :=
          hqp.dvd_mul.mp (hq_lcm2.trans (Nat.lcm_dvd_mul p2.1 p2.2))
        simp [ha1, ha2] at h1' h2'
        simp [h1', h2']
    have hpf1 : p1.1.primeFactors = p2.1.primeFactors := by
      ext q
      simp only [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hqp, hqd1, _⟩
        have hqd : q ∣ d := hqd1.trans hp1.1.1.1
        have hq_mem : q ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hd.ne_zero⟩
        have hqd2 := (hdvd1 q hq_mem).mp hqd1
        exact ⟨hqp, hqd2, ne_zero_of_dvd_ne_zero hd.ne_zero hp2.1.1.1⟩
      · rintro ⟨hqp, hqd2, _⟩
        have hqd : q ∣ d := hqd2.trans hp2.1.1.1
        have hq_mem : q ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hd.ne_zero⟩
        have hqd1 := (hdvd1 q hq_mem).mpr hqd2
        exact ⟨hqp, hqd1, ne_zero_of_dvd_ne_zero hd.ne_zero hp1.1.1.1⟩
    have hpf2 : p1.2.primeFactors = p2.2.primeFactors := by
      ext q
      simp only [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hqp, hqd1, _⟩
        have hqd : q ∣ d := hqd1.trans hp1.1.2.1
        have hq_mem : q ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hd.ne_zero⟩
        have hqd2 := (hdvd2 q hq_mem).mp hqd1
        exact ⟨hqp, hqd2, ne_zero_of_dvd_ne_zero hd.ne_zero hp2.1.2.1⟩
      · rintro ⟨hqp, hqd2, _⟩
        have hqd : q ∣ d := hqd2.trans hp2.1.2.1
        have hq_mem : q ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hd.ne_zero⟩
        have hqd1 := (hdvd2 q hq_mem).mpr hqd2
        exact ⟨hqp, hqd1, ne_zero_of_dvd_ne_zero hd.ne_zero hp1.1.2.1⟩
    have heq1 : p1.1 = p2.1 := by
      rw [← Nat.prod_primeFactors_of_squarefree (hd.squarefree_of_dvd hp1.1.1.1),
        ← Nat.prod_primeFactors_of_squarefree (hd.squarefree_of_dvd hp2.1.1.1), hpf1]
    have heq2 : p1.2 = p2.2 := by
      rw [← Nat.prod_primeFactors_of_squarefree (hd.squarefree_of_dvd hp1.1.2.1),
        ← Nat.prod_primeFactors_of_squarefree (hd.squarefree_of_dvd hp2.1.2.1), hpf2]
    exact Prod.ext heq1 heq2
  have hcard : S.card ≤ Fintype.card (d.primeFactors → Fin 3) :=
    Finset.card_le_card_of_injOn f (fun _ _ => by simp) hinj
  have hcard' : S.card ≤ 3 ^ d.primeFactors.card := by
    simpa [Fintype.card_fun, Fintype.card_coe] using hcard
  exact_mod_cast hcard'

private lemma lambdaSquared_optWeights_eq_zero_of_level_lt (s : SelbergSieve) {d : ℕ}
    (hdP : d ∈ Nat.divisors s.prodPrimes) (hd_gt : s.level < (d : ℝ)) :
    BoundingSieve.lambdaSquared (selbergOptWeights s) d = 0 := by
  rw [BoundingSieve.lambdaSquared]
  refine Finset.sum_eq_zero ?_
  intro d1 hd1
  refine Finset.sum_eq_zero ?_
  intro d2 hd2
  split_ifs with hlcm
  · by_cases h1 : d1 ∈ levelDivisors s
    · by_cases h2 : d2 ∈ levelDivisors s
      · exfalso
        have h1_le : (d1 : ℝ) ^ 2 ≤ s.level := (Finset.mem_filter.mp h1).2
        have h2_le : (d2 : ℝ) ^ 2 ≤ s.level := (Finset.mem_filter.mp h2).2
        have hd_pos : 0 < d :=
          Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero BoundingSieve.prodPrimes_ne_zero
            (Nat.mem_divisors.mp hdP).1)
        have hd1_pos : 0 < d1 :=
          Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hd_pos.ne' (Nat.dvd_of_mem_divisors hd1))
        have hd2_pos : 0 < d2 :=
          Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hd_pos.ne' (Nat.dvd_of_mem_divisors hd2))
        have hd_le_mul : d ≤ d1 * d2 := by
          rw [hlcm]
          exact Nat.le_of_dvd (Nat.mul_pos hd1_pos hd2_pos) (Nat.lcm_dvd_mul d1 d2)
        have hsq_le : (d : ℝ) ^ 2 ≤ s.level ^ 2 := by
          have hcast : (d : ℝ) ≤ (d1 : ℝ) * (d2 : ℝ) := by exact_mod_cast hd_le_mul
          have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          have h12_nn : (0 : ℝ) ≤ (d1 : ℝ) ^ 2 := sq_nonneg _
          have h22_nn : (0 : ℝ) ≤ (d2 : ℝ) ^ 2 := sq_nonneg _
          have hlev_nn : (0 : ℝ) ≤ s.level := le_trans zero_le_one s.one_le_level
          calc
            (d : ℝ) ^ 2 ≤ ((d1 : ℝ) * (d2 : ℝ)) ^ 2 := by nlinarith
            _ = (d1 : ℝ) ^ 2 * (d2 : ℝ) ^ 2 := by ring
            _ ≤ s.level * s.level := by gcongr
            _ = s.level ^ 2 := by ring
        have hlev_nn : 0 ≤ s.level := le_trans zero_le_one s.one_le_level
        nlinarith [hd_gt, hsq_le, hlev_nn]
      · simp [(selbergOptWeights_one_and_support s).2 d2 h2]
    · simp [(selbergOptWeights_one_and_support s).2 d1 h1]
  · rfl

private lemma abs_lambdaSquared_optWeights_le_three_pow (s : SelbergSieve) {d : ℕ}
    (hdP : d ∈ Nat.divisors s.prodPrimes) :
    |BoundingSieve.lambdaSquared (selbergOptWeights s) d| ≤ (3 : ℝ) ^ d.primeFactors.card := by
  have hsq : Squarefree d := BoundingSieve.squarefree_of_mem_divisors_prodPrimes hdP
  calc
    |BoundingSieve.lambdaSquared (selbergOptWeights s) d|
        = |∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
            if d = d1.lcm d2 then selbergOptWeights s d1 * selbergOptWeights s d2 else 0| := rfl
    _ ≤ ∑ d1 ∈ d.divisors, |∑ d2 ∈ d.divisors,
            if d = d1.lcm d2 then selbergOptWeights s d1 * selbergOptWeights s d2 else 0| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
            |if d = d1.lcm d2 then selbergOptWeights s d1 * selbergOptWeights s d2 else 0| := by
          gcongr with d1
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
            (if d = d1.lcm d2 then (1 : ℝ) else 0) := by
          gcongr with d1 _ d2 _
          split_ifs
          · rw [abs_mul]
            have h1 := abs_selbergOptWeights_le_one s d1
            have h2 := abs_selbergOptWeights_le_one s d2
            nlinarith [abs_nonneg (selbergOptWeights s d1), abs_nonneg (selbergOptWeights s d2)]
          · simp
    _ = (((d.divisors ×ˢ d.divisors).filter (fun p => d = p.1.lcm p.2)).card : ℝ) := by
          rw [← Finset.sum_product']
          simp [Finset.sum_boole]
    _ ≤ (3 : ℝ) ^ d.primeFactors.card := card_lcm_pairs_le_three_pow hsq

/-- Theorem 5: Fundamental level-truncated Selberg sieve upper bound with `3 ^ ω(d)` remainder weights. -/
theorem selberg_sieve_fundamental_level_bound (s : SelbergSieve) :
    s.siftedSum ≤
      s.totalMass / selbergGainSum s +
        ∑ d ∈ (Nat.divisors s.prodPrimes).filter (fun d : ℕ => (d : ℝ) ≤ s.level),
          (3 : ℝ) ^ d.primeFactors.card * |s.rem d| := by
  have hmain :
      s.siftedSum ≤
        s.totalMass * s.mainSum (BoundingSieve.lambdaSquared (selbergOptWeights s)) +
          s.errSum (BoundingSieve.lambdaSquared (selbergOptWeights s)) :=
    BoundingSieve.siftedSum_le_mainSum_errSum_of_upperMoebius (s := s.toBoundingSieve)
      (BoundingSieve.lambdaSquared (selbergOptWeights s))
      (upperMoebius_lambdaSquared_selbergOptWeights s)
  rw [selberg_mainSum_optWeights_eq_inv_gainSum s, ← div_eq_mul_inv] at hmain
  have herr :
      s.errSum (BoundingSieve.lambdaSquared (selbergOptWeights s)) ≤
        ∑ d ∈ (Nat.divisors s.prodPrimes).filter (fun d : ℕ => (d : ℝ) ≤ s.level),
          (3 : ℝ) ^ d.primeFactors.card * |s.rem d| := by
    rw [BoundingSieve.errSum, ← Finset.sum_filter_add_sum_filter_not (Nat.divisors s.prodPrimes)
      (fun d : ℕ => (d : ℝ) ≤ s.level)]
    have hzero :
        (∑ d ∈ (Nat.divisors s.prodPrimes).filter (fun d : ℕ => ¬ (d : ℝ) ≤ s.level),
          |BoundingSieve.lambdaSquared (selbergOptWeights s) d| * |s.rem d|) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro d hd
      rw [Finset.mem_filter] at hd
      have hd_gt : s.level < (d : ℝ) := lt_of_not_ge hd.2
      rw [lambdaSquared_optWeights_eq_zero_of_level_lt s hd.1 hd_gt, abs_zero, zero_mul]
    rw [hzero, add_zero]
    gcongr with d hd
    rw [Finset.mem_filter] at hd
    exact abs_lambdaSquared_optWeights_le_three_pow s hd.1
  linarith

/-! ## Layer 2: Local Stem-Field `m : 0` Root Dichotomy & Kummer Character Orthogonality -/

private lemma zmod_mul_eq_card_dichotomy {N m r : ℕ} [NeZero N] (hm : 0 < m) (hr : 0 < r)
    (hN : N = m * r) (t : ZMod N) :
    (if (r : ZMod N) * t = 0 then m else 0) =
      (Finset.univ.filter (fun y : ZMod N => (m : ZMod N) * y = t)).card := by
  subst hN
  have hrt_iff : (r : ZMod (m * r)) * t = 0 ↔ m ∣ t.val := by
    rw [← ZMod.val_eq_zero]
    have hval : ((r : ZMod (m * r)) * t).val = (r * t.val) % (m * r) := by
      rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
    rw [hval, ← Nat.dvd_iff_mod_eq_zero]
    constructor
    · intro h
      exact (Nat.mul_dvd_mul_iff_right hr).mp (by simpa [mul_comm] using h)
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      calc
        r * t.val = r * (m * k) := by rw [hk]
        _ = (m * r) * k := by ring
  by_cases hdiv : m ∣ t.val
  · have hrt0 : (r : ZMod (m * r)) * t = 0 := hrt_iff.mpr hdiv
    rw [ite_eq_left hrt0]
    rcases hdiv with ⟨k, hk⟩
    have hk_lt : k < r := by
      have ht_lt : t.val < m * r := ZMod.val_lt t
      rw [hk] at ht_lt
      exact Nat.lt_of_mul_lt_mul_left ht_lt
    have hy_iff : ∀ y : ZMod (m * r),
        (m : ZMod (m * r)) * y = t ↔ y.val % r = k := by
      intro y
      have hval : ((m : ZMod (m * r)) * y).val = (m * y.val) % (m * r) := by
        rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
      constructor
      · intro heq
        have hveq : (m * y.val) % (m * r) = m * k := by
          rw [← hval, heq, hk]
        rw [Nat.mul_mod_mul_left] at hveq
        exact Nat.mul_left_cancel hm hveq
      · intro hmod
        apply ZMod.val_injective
        rw [hval, hk, Nat.mul_mod_mul_left, hmod]
    symm
    trans (Finset.univ : Finset (Fin m)).card
    · refine Finset.card_nbij'
        (fun y : ZMod (m * r) =>
          (⟨y.val / r, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (ZMod.val_lt y) (mul_comm m r))⟩ : Fin m))
        (fun j : Fin m => ((k + r * j.val : ℕ) : ZMod (m * r))) ?_ ?_ ?_ ?_
      · intro _ _
        exact Finset.mem_coe.mpr (Finset.mem_univ _)
      · intro j _
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hy_iff]
        have hlt_mr : k + r * j.val < m * r := by
          calc
            k + r * j.val < r + r * j.val := by omega
            _ = r * (j.val + 1) := by ring
            _ ≤ r * m := Nat.mul_le_mul_left r j.isLt
            _ = m * r := by ring
        rw [ZMod.val_natCast_of_lt hlt_mr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk_lt]
      · intro y hy
        rw [Finset.mem_coe, Finset.mem_filter] at hy
        have hy_mod : y.val % r = k := (hy_iff y).mp hy.2
        apply ZMod.val_injective
        have hlt_mr : k + r * (y.val / r) < m * r := by
          rw [← hy_mod, Nat.mod_add_div]
          exact ZMod.val_lt y
        rw [ZMod.val_natCast_of_lt hlt_mr, ← hy_mod, Nat.mod_add_div]
      · intro j _
        ext
        have hlt_mr : k + r * j.val < m * r := by
          calc
            k + r * j.val < r + r * j.val := by omega
            _ = r * (j.val + 1) := by ring
            _ ≤ r * m := Nat.mul_le_mul_left r j.isLt
            _ = m * r := by ring
        dsimp only
        rw [ZMod.val_natCast_of_lt hlt_mr, mul_comm r j.val,
          Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt hk_lt, zero_add]
    · exact Finset.card_fin m
  · have hrt_ne : (r : ZMod (m * r)) * t ≠ 0 := mt hrt_iff.mp hdiv
    rw [ite_eq_right hrt_ne]
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _ heq
    apply hdiv
    have hveq : (m * y.val) % (m * r) = t.val := by
      have h1 := congrArg ZMod.val heq
      rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod] at h1
      exact h1
    rw [Nat.mul_mod_mul_left] at hveq
    rw [← hveq]
    exact dvd_mul_right m (y.val % r)

/-- Theorem 6a: Exact `{m, 0}` local root-count dichotomy in `ZMod q` (`q` prime, `m ∣ q - 1`). -/
theorem stem_field_degree_one_root_dichotomy (q m : ℕ) [Fact q.Prime]
    (hm : 0 < m) (hmq : m ∣ q - 1) (a : ZMod q) (ha : a ≠ 0) :
    (if a ^ ((q - 1) / m) = 1 then m else 0) =
      (Finset.univ.filter (fun x : ZMod q => x ^ m = a)).card := by
  have hq : q.Prime := Fact.out
  have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
  set r := (q - 1) / m
  have hmr_eq : m * r = q - 1 := Nat.mul_div_cancel' hmq
  have hr : 0 < r := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hmr_eq; omega)
  set N := Nat.card (ZMod q)ˣ
  have hN : N = m * r := by
    dsimp only [N]
    rw [Nat.card_eq_fintype_card, ZMod.card_units, hmr_eq]
  have hN_ne : N ≠ 0 := by rw [hN]; exact (Nat.mul_pos hm hr).ne'
  have : NeZero N := ⟨hN_ne⟩
  let e : Multiplicative (ZMod N) ≃* (ZMod q)ˣ :=
    zmodCyclicMulEquiv (ZMod.isCyclic_units_prime hq)
  let u0 : (ZMod q)ˣ := Units.mk0 a ha
  let t : ZMod N := Multiplicative.toAdd (e.symm u0)
  have hu0_eq : e (Multiplicative.ofAdd t) = u0 := by
    simp [t]
  have hpow_r : a ^ r = 1 ↔ (r : ZMod N) * t = 0 := by
    have h1 : a ^ r = 1 ↔ u0 ^ r = 1 := by
      simp [u0, ← Units.val_eq_one, Units.val_pow_eq_pow_val]
    rw [h1, ← hu0_eq, ← map_pow, e.map_eq_one_iff]
    rw [← ofAdd_nsmul, ofAdd_eq_one, nsmul_eq_mul]
  have hcard_filter :
      (Finset.univ.filter (fun x : ZMod q => x ^ m = a)).card =
        (Finset.univ.filter (fun y : ZMod N => (m : ZMod N) * y = t)).card := by
    have h1 :
        (Finset.univ.filter (fun x : ZMod q => x ^ m = a)).card =
          (Finset.univ.filter (fun u : (ZMod q)ˣ => u ^ m = u0)).card := by
      refine Finset.card_nbij'
        (fun x => if hx : x = 0 then 1 else Units.mk0 x hx)
        (fun u => (u : ZMod q)) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
        have hx0 : x ≠ 0 := by
          intro h0
          rw [h0, zero_pow hm.ne'] at hx
          exact ha hx.2.symm
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [hx0, ↓reduceDIte]
        apply Units.ext
        simpa [u0, Units.val_pow_eq_pow_val] using hx.2
      · intro u hu
        rw [Finset.mem_coe, Finset.mem_filter] at hu ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hval := congrArg (fun v : (ZMod q)ˣ => (v : ZMod q)) hu.2
        simpa [u0, Units.val_pow_eq_pow_val] using hval
      · intro x hx
        rw [Finset.mem_coe, Finset.mem_filter] at hx
        have hx0 : x ≠ 0 := by
          intro h0
          rw [h0, zero_pow hm.ne'] at hx
          exact ha hx.2.symm
        simp [hx0]
      · intro u _
        simp [u.ne_zero]
    rw [h1]
    refine Finset.card_nbij'
      (fun u => Multiplicative.toAdd (e.symm u))
      (fun y => e (Multiplicative.ofAdd y)) ?_ ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_coe, Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hpow_m : (e (Multiplicative.ofAdd (Multiplicative.toAdd (e.symm u)))) ^ m = u0 := by
        simpa using hu.2
      rw [← hu0_eq, ← map_pow, e.apply_eq_iff_eq, ← ofAdd_nsmul] at hpow_m
      have hpow_m' : m • Multiplicative.toAdd (e.symm u) = t := by
        exact hpow_m
      rwa [nsmul_eq_mul] at hpow_m'
    · intro y hy
      rw [Finset.mem_coe, Finset.mem_filter] at hy ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hu0_eq, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, hy.2]
    · intro u _
      simp
    · intro y _
      simp
  rw [hcard_filter]
  by_cases ha_r : a ^ r = 1
  · have hrt0 : (r : ZMod N) * t = 0 := hpow_r.mp ha_r
    rw [ite_eq_left ha_r, ← zmod_mul_eq_card_dichotomy hm hr hN t, ite_eq_left hrt0]
  · have hrt_ne : (r : ZMod N) * t ≠ 0 := mt hpow_r.mpr ha_r
    rw [ite_eq_right ha_r, ← zmod_mul_eq_card_dichotomy hm hr hN t, ite_eq_right hrt_ne]

/-- Theorem 6b: Real-valued `1 / m` root-count projection identity in `ZMod q`. -/
theorem stem_field_degree_one_root_dichotomy_real (q m : ℕ) [Fact q.Prime]
    (hm : 0 < m) (hmq : m ∣ q - 1) (a : ZMod q) (ha : a ≠ 0) :
    (if a ^ ((q - 1) / m) = 1 then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun x : ZMod q => x ^ m = a)).card : ℝ) / (m : ℝ) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hcard := congrArg (fun k : ℕ => (k : ℝ))
    (stem_field_degree_one_root_dichotomy q m hm hmq a ha)
  rw [← hcard]
  split_ifs
  · simp [hm_ne]
  · simp

/-- Theorem 7a: Kummer character orthogonality over `m`-th primitive roots of unity (`ℂ`). -/
theorem kummer_character_orthogonality_indicator {m : ℕ} (hm : 0 < m)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (e : ℕ) :
    (∑ j ∈ Finset.range m, (ζ ^ e) ^ j) / (m : ℂ) = if m ∣ e then (1 : ℂ) else 0 := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  by_cases hme : m ∣ e
  · have h1 : ζ ^ e = 1 := (hζ.pow_eq_one_iff_dvd e).mpr hme
    rw [ite_eq_left hme]
    simp [h1, hm_ne]
  · have hne : ζ ^ e ≠ 1 := by
      intro h1
      exact hme ((hζ.pow_eq_one_iff_dvd e).mp h1)
    rw [ite_eq_right hme, geom_sum_eq hne]
    have hpow : (ζ ^ e) ^ m = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    simp [hpow]

/-- Theorem 7b: Exponent-product variant `ζ ^ (j * e)` of Kummer character orthogonality (`ℂ`). -/
theorem kummer_character_orthogonality_indicator_mul {m : ℕ} (hm : 0 < m)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (e : ℕ) :
    (∑ j ∈ Finset.range m, ζ ^ (j * e)) / (m : ℂ) = if m ∣ e then (1 : ℂ) else 0 := by
  have hsum : (∑ j ∈ Finset.range m, ζ ^ (j * e)) = ∑ j ∈ Finset.range m, (ζ ^ e) ^ j := by
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [← pow_mul, mul_comm e j]
  rw [hsum]
  exact kummer_character_orthogonality_indicator hm hζ e

/-- Theorem 7c: Real-part Kummer character orthogonality indicator (`ℝ`). -/
theorem kummer_character_orthogonality_indicator_re {m : ℕ} (hm : 0 < m)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (e : ℕ) :
    ((∑ j ∈ Finset.range m, ζ ^ (j * e)) / (m : ℂ)).re = if m ∣ e then (1 : ℝ) else 0 := by
  rw [kummer_character_orthogonality_indicator_mul hm hζ e]
  split_ifs <;> simp

/-! ## Layer 3: Rational-Norm Kummer–Selberg Exchange Upper Bound -/

/-- The sifted sum weighted by a pointwise Kummer indicator `ind : ℕ → ℝ`. -/
noncomputable def siftedKummerSum (s : BoundingSieve) (ind : ℕ → ℝ) : ℝ :=
  ∑ n ∈ s.support, if Nat.Coprime s.prodPrimes n then s.weights n * ind n else 0

/-- Theorem 8: Unconditional Kummer–Selberg exchange upper bound on rational moduli `d ≤ s.level`. -/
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
            |∑ n ∈ s.support, if d ∣ n then s.weights n * χ j n else 0| := by
  let μPlus := BoundingSieve.lambdaSquared (selbergOptWeights s)
  have hμ : BoundingSieve.IsUpperMoebius μPlus := upperMoebius_lambdaSquared_selbergOptWeights s
  have hstep1 :
      siftedKummerSum s.toBoundingSieve ind ≤
        ∑ n ∈ s.support, s.weights n * ind n * ∑ d ∈ (Nat.gcd s.prodPrimes n).divisors, μPlus d := by
    rw [siftedKummerSum]
    calc
      ∑ n ∈ s.support, (if Nat.Coprime s.prodPrimes n then s.weights n * ind n else 0)
          = ∑ n ∈ s.support, s.weights n * ind n * (if Nat.gcd s.prodPrimes n = 1 then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl ?_
            intro n _
            simp [Nat.Coprime]
      _ ≤ ∑ n ∈ s.support, s.weights n * ind n * ∑ d ∈ (Nat.gcd s.prodPrimes n).divisors, μPlus d := by
            gcongr with n hn
            · exact mul_nonneg (s.weights_nonneg n) (hind_nonneg n hn)
            · exact hμ (Nat.gcd s.prodPrimes n)
  have hstep2 :
      (∑ n ∈ s.support, s.weights n * ind n * ∑ d ∈ (Nat.gcd s.prodPrimes n).divisors, μPlus d) =
        ∑ d ∈ Nat.divisors s.prodPrimes,
          μPlus d * ∑ n ∈ s.support, (if d ∣ n then s.weights n * ind n else 0) := by
    calc
      ∑ n ∈ s.support, s.weights n * ind n * ∑ d ∈ (Nat.gcd s.prodPrimes n).divisors, μPlus d
          = ∑ n ∈ s.support, ∑ d ∈ Nat.divisors s.prodPrimes,
              if d ∣ n then s.weights n * ind n * μPlus d else 0 := by
            refine Finset.sum_congr rfl ?_
            intro n _
            rw [Finset.mul_sum, ← Finset.sum_filter]
            have hsub :
                (Nat.gcd s.prodPrimes n).divisors =
                  (Nat.divisors s.prodPrimes).filter (fun d => d ∣ n) := by
              rw [← Nat.divisors_filter_dvd_of_dvd BoundingSieve.prodPrimes_ne_zero (Nat.gcd_dvd_left _ _)]
              ext x
              simp +contextual [Nat.dvd_gcd_iff]
            rw [hsub, Finset.sum_filter]
      _ = ∑ d ∈ Nat.divisors s.prodPrimes, ∑ n ∈ s.support,
              if d ∣ n then s.weights n * ind n * μPlus d else 0 := Finset.sum_comm
      _ = ∑ d ∈ Nat.divisors s.prodPrimes,
              μPlus d * ∑ n ∈ s.support, (if d ∣ n then s.weights n * ind n else 0) := by
            refine Finset.sum_congr rfl ?_
            intro d _
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro n _
            split_ifs <;> ring
  have hdecomp_d : ∀ d : ℕ,
      (∑ n ∈ s.support, if d ∣ n then s.weights n * ind n else 0) =
        ((δ₂ : ℝ) / (m : ℝ)) * s.multSum d +
          (1 / (m : ℝ)) * ∑ j ∈ J_osc, ∑ n ∈ s.support,
            if d ∣ n then s.weights n * χ j n else 0 := by
    intro d
    calc
      (∑ n ∈ s.support, if d ∣ n then s.weights n * ind n else 0)
          = ∑ n ∈ s.support,
              ((if d ∣ n then ((δ₂ : ℝ) / (m : ℝ)) * s.weights n else 0) +
                (if d ∣ n then (1 / (m : ℝ)) * ∑ j ∈ J_osc, s.weights n * χ j n else 0)) := by
            refine Finset.sum_congr rfl ?_
            intro n hn
            rw [hind_decomp n hn]
            split_ifs
            · simp only [mul_add, Finset.mul_sum]; ring_nf
            · simp
      _ = (∑ n ∈ s.support, if d ∣ n then ((δ₂ : ℝ) / (m : ℝ)) * s.weights n else 0) +
            (∑ n ∈ s.support, if d ∣ n then (1 / (m : ℝ)) * ∑ j ∈ J_osc, s.weights n * χ j n else 0) := by
            rw [Finset.sum_add_distrib]
      _ = ((δ₂ : ℝ) / (m : ℝ)) * s.multSum d +
            (1 / (m : ℝ)) * ∑ j ∈ J_osc, ∑ n ∈ s.support,
              if d ∣ n then s.weights n * χ j n else 0 := by
            congr 1
            · rw [BoundingSieve.multSum, Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro n _
              split_ifs <;> ring
            · have h_exch :
                  (∑ n ∈ s.support, if d ∣ n then (1 / (m : ℝ)) * ∑ j ∈ J_osc, s.weights n * χ j n else 0) =
                    ∑ n ∈ s.support, ∑ j ∈ J_osc,
                      if d ∣ n then (1 / (m : ℝ)) * (s.weights n * χ j n) else 0 := by
                refine Finset.sum_congr rfl ?_
                intro n _
                split_ifs
                · rw [Finset.mul_sum]
                · simp
              rw [h_exch, Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro j _
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro n _
              split_ifs <;> simp
  have hsplit :
      (∑ d ∈ Nat.divisors s.prodPrimes,
          μPlus d * ∑ n ∈ s.support, (if d ∣ n then s.weights n * ind n else 0)) =
        ((δ₂ : ℝ) / (m : ℝ)) * (∑ d ∈ Nat.divisors s.prodPrimes, μPlus d * s.multSum d) +
          (1 / (m : ℝ)) * ∑ j ∈ J_osc, ∑ d ∈ Nat.divisors s.prodPrimes,
            μPlus d * ∑ n ∈ s.support, if d ∣ n then s.weights n * χ j n else 0 := by
    calc
      ∑ d ∈ Nat.divisors s.prodPrimes,
          μPlus d * ∑ n ∈ s.support, (if d ∣ n then s.weights n * ind n else 0)
          = ∑ d ∈ Nat.divisors s.prodPrimes,
              (μPlus d * (((δ₂ : ℝ) / (m : ℝ)) * s.multSum d) +
                μPlus d * ((1 / (m : ℝ)) * ∑ j ∈ J_osc, ∑ n ∈ s.support,
                  if d ∣ n then s.weights n * χ j n else 0)) := by
            refine Finset.sum_congr rfl ?_
            intro d _
            rw [hdecomp_d d, mul_add]
      _ = ((δ₂ : ℝ) / (m : ℝ)) * (∑ d ∈ Nat.divisors s.prodPrimes, μPlus d * s.multSum d) +
            (1 / (m : ℝ)) * ∑ j ∈ J_osc, ∑ d ∈ Nat.divisors s.prodPrimes,
              μPlus d * ∑ n ∈ s.support, if d ∣ n then s.weights n * χ j n else 0 := by
            rw [Finset.sum_add_distrib]
            congr 1
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro d _; ring
            · have h2 :
                  ∑ d ∈ Nat.divisors s.prodPrimes,
                      μPlus d * ((1 / (m : ℝ)) * ∑ j ∈ J_osc, ∑ n ∈ s.support,
                        if d ∣ n then s.weights n * χ j n else 0) =
                    ∑ d ∈ Nat.divisors s.prodPrimes, ∑ j ∈ J_osc,
                      (1 / (m : ℝ)) * (μPlus d * ∑ n ∈ s.support,
                        if d ∣ n then s.weights n * χ j n else 0) := by
                refine Finset.sum_congr rfl ?_
                intro d _
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl ?_
                intro j _; ring
              rw [h2, Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro j _
              rw [Finset.mul_sum]
  have hmain_bound :
      (∑ d ∈ Nat.divisors s.prodPrimes, μPlus d * s.multSum d) ≤
        s.totalMass / selbergGainSum s +
          ∑ d ∈ (Nat.divisors s.prodPrimes).filter (fun d : ℕ => (d : ℝ) ≤ s.level),
            (3 : ℝ) ^ d.primeFactors.card * |s.rem d| := by
    calc
      ∑ d ∈ Nat.divisors s.prodPrimes, μPlus d * s.multSum d
          = s.totalMass * s.mainSum μPlus + ∑ d ∈ Nat.divisors s.prodPrimes, μPlus d * s.rem d := by
            rw [BoundingSieve.mainSum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl ?_
            intro d _
            rw [BoundingSieve.rem]
            ring
      _ = s.totalMass / selbergGainSum s + ∑ d ∈ Nat.divisors s.prodPrimes, μPlus d * s.rem d := by
            rw [selberg_mainSum_optWeights_eq_inv_gainSum s, ← div_eq_mul_inv]
      _ ≤ s.totalMass / selbergGainSum s +
            ∑ d ∈ (Nat.divisors s.prodPrimes).filter (fun d : ℕ => (d : ℝ) ≤ s.level),
              (3 : ℝ) ^ d.primeFactors.card * |s.rem d| := by
            gcongr
            rw [← Finset.sum_filter_add_sum_filter_not (Nat.divisors s.prodPrimes)
              (fun d : ℕ => (d : ℝ) ≤ s.level)]
            have hzero :
                (∑ d ∈ (Nat.divisors s.prodPrimes).filter (fun d : ℕ => ¬ (d : ℝ) ≤ s.level),
                  μPlus d * s.rem d) = 0 := by
              refine Finset.sum_eq_zero ?_
              intro d hd
              rw [Finset.mem_filter] at hd
              change BoundingSieve.lambdaSquared (selbergOptWeights s) d * s.rem d = 0
              rw [lambdaSquared_optWeights_eq_zero_of_level_lt s hd.1 (lt_of_not_ge hd.2), zero_mul]
            rw [hzero, add_zero]
            refine Finset.sum_le_sum fun d hd => ?_
            rw [Finset.mem_filter] at hd
            calc
              μPlus d * s.rem d ≤ |μPlus d * s.rem d| := le_abs_self _
              _ = |μPlus d| * |s.rem d| := abs_mul _ _
              _ ≤ (3 : ℝ) ^ d.primeFactors.card * |s.rem d| := by
                gcongr
                exact abs_lambdaSquared_optWeights_le_three_pow s hd.1
  have hosc_bound : ∀ j ∈ J_osc,
      (∑ d ∈ Nat.divisors s.prodPrimes,
          μPlus d * ∑ n ∈ s.support, if d ∣ n then s.weights n * χ j n else 0) ≤
        ∑ d ∈ (Nat.divisors s.prodPrimes).filter (fun d : ℕ => (d : ℝ) ≤ s.level),
          (3 : ℝ) ^ d.primeFactors.card *
            |∑ n ∈ s.support, if d ∣ n then s.weights n * χ j n else 0| := by
    intro j _
    rw [← Finset.sum_filter_add_sum_filter_not (Nat.divisors s.prodPrimes)
      (fun d : ℕ => (d : ℝ) ≤ s.level)]
    have hzero :
        (∑ d ∈ (Nat.divisors s.prodPrimes).filter (fun d : ℕ => ¬ (d : ℝ) ≤ s.level),
          μPlus d * ∑ n ∈ s.support, if d ∣ n then s.weights n * χ j n else 0) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro d hd
      rw [Finset.mem_filter] at hd
      change BoundingSieve.lambdaSquared (selbergOptWeights s) d *
        (∑ n ∈ s.support, if d ∣ n then s.weights n * χ j n else 0) = 0
      rw [lambdaSquared_optWeights_eq_zero_of_level_lt s hd.1 (lt_of_not_ge hd.2), zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_le_sum fun d hd => ?_
    rw [Finset.mem_filter] at hd
    calc
      μPlus d * ∑ n ∈ s.support, (if d ∣ n then s.weights n * χ j n else 0)
          ≤ |μPlus d * ∑ n ∈ s.support, (if d ∣ n then s.weights n * χ j n else 0)| := le_abs_self _
      _ = |μPlus d| * |∑ n ∈ s.support, (if d ∣ n then s.weights n * χ j n else 0)| := abs_mul _ _
      _ ≤ (3 : ℝ) ^ d.primeFactors.card *
            |∑ n ∈ s.support, (if d ∣ n then s.weights n * χ j n else 0)| := by
          gcongr
          exact abs_lambdaSquared_optWeights_le_three_pow s hd.1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hdelta_nn : 0 ≤ (δ₂ : ℝ) / (m : ℝ) := div_nonneg (Nat.cast_nonneg δ₂) hm_pos.le
  have hinv_m_nn : 0 ≤ (1 : ℝ) / (m : ℝ) := div_nonneg zero_le_one hm_pos.le
  calc
    siftedKummerSum s.toBoundingSieve ind
        ≤ ∑ n ∈ s.support, s.weights n * ind n * ∑ d ∈ (Nat.gcd s.prodPrimes n).divisors, μPlus d := hstep1
    _ = ∑ d ∈ Nat.divisors s.prodPrimes,
          μPlus d * ∑ n ∈ s.support, (if d ∣ n then s.weights n * ind n else 0) := hstep2
    _ = ((δ₂ : ℝ) / (m : ℝ)) * (∑ d ∈ Nat.divisors s.prodPrimes, μPlus d * s.multSum d) +
          (1 / (m : ℝ)) * ∑ j ∈ J_osc, ∑ d ∈ Nat.divisors s.prodPrimes,
            μPlus d * ∑ n ∈ s.support, if d ∣ n then s.weights n * χ j n else 0 := hsplit
    _ ≤ ((δ₂ : ℝ) / (m : ℝ)) * (s.totalMass / selbergGainSum s +
          ∑ d ∈ (Nat.divisors s.prodPrimes).filter (fun d : ℕ => (d : ℝ) ≤ s.level),
            (3 : ℝ) ^ d.primeFactors.card * |s.rem d|) +
          (1 / (m : ℝ)) * ∑ j ∈ J_osc,
            ∑ d ∈ (Nat.divisors s.prodPrimes).filter (fun d : ℕ => (d : ℝ) ≤ s.level),
              (3 : ℝ) ^ d.primeFactors.card *
                |∑ n ∈ s.support, if d ∣ n then s.weights n * χ j n else 0| := by
          gcongr with j hj
          exact hosc_bound j hj
    _ = ((δ₂ : ℝ) / (m : ℝ)) * (s.totalMass / selbergGainSum s) +
        ((δ₂ : ℝ) / (m : ℝ)) *
          (∑ d ∈ (Nat.divisors s.prodPrimes).filter (fun d : ℕ => (d : ℝ) ≤ s.level),
            (3 : ℝ) ^ d.primeFactors.card * |s.rem d|) +
        (1 / (m : ℝ)) * ∑ j ∈ J_osc,
          ∑ d ∈ (Nat.divisors s.prodPrimes).filter (fun d : ℕ => (d : ℝ) ≤ s.level),
            (3 : ℝ) ^ d.primeFactors.card *
              |∑ n ∈ s.support, if d ∣ n then s.weights n * χ j n else 0| := by ring

/-! ## Layer 4: Heath-Brown Interval Dichotomy, Distribution Level & Spike Flattening -/

private lemma list_prod_ge_one {ls : List ℝ} (hls : ∀ x ∈ ls, 1 ≤ x) : 1 ≤ ls.prod := by
  induction ls with
  | nil => simp
  | cons a tl ih =>
    have ha : 1 ≤ a := hls a (by simp)
    have htl : 1 ≤ tl.prod := ih (fun x hx => hls x (by simp [hx]))
    rw [List.prod_cons]
    nlinarith

private lemma exists_sublist_prod_mem_interval (D M : ℝ) (hD : 1 ≤ D) (hDM : D ^ 2 ≤ M) :
    ∀ (xs : List ℝ), (∀ x ∈ xs, 1 ≤ x ∧ x ≤ M) → D ≤ xs.prod →
      ∃ ys : List ℝ, ys.Sublist xs ∧ D ≤ ys.prod ∧ ys.prod ≤ M := by
  intro xs hxs hprod
  induction xs with
  | nil =>
    simp only [List.prod_nil] at hprod ⊢
    refine ⟨[], List.Sublist.refl [], hprod, ?_⟩
    have h1D2 : 1 ≤ D ^ 2 := by nlinarith
    exact le_trans h1D2 hDM
  | cons a tl ih =>
    have ha : 1 ≤ a ∧ a ≤ M := hxs a (by simp)
    have htl : ∀ x ∈ tl, 1 ≤ x ∧ x ≤ M := fun x hx => hxs x (by simp [hx])
    by_cases haD : D ≤ a
    · refine ⟨[a], ?_, ?_, ?_⟩
      · exact List.Sublist.cons_cons a (List.nil_sublist tl)
      · simpa using haD
      · simpa using ha.2
    · have ha_lt : a < D := lt_of_not_ge haD
      by_cases htlD : D ≤ tl.prod
      · rcases ih htl htlD with ⟨ys, hys_sub, hys_ge, hys_le⟩
        exact ⟨ys, List.Sublist.cons a hys_sub, hys_ge, hys_le⟩
      · have htl_lt : tl.prod < D := lt_of_not_ge htlD
        have htl_ge1 : 1 ≤ tl.prod := list_prod_ge_one (fun x hx => (htl x hx).1)
        refine ⟨a :: tl, List.Sublist.refl _, hprod, ?_⟩
        rw [List.prod_cons]
        have ha_nn : 0 ≤ a := by linarith [ha.1]
        have htl_nn : 0 ≤ tl.prod := by linarith
        have hmul_le : a * tl.prod ≤ D ^ 2 := by nlinarith
        exact le_trans hmul_le hDM

/-- Theorem 9: Heath-Brown blind-spot-free Type-I / Type-II interval dichotomy (`1 ≤ D, D^3 ≤ X`). -/
theorem heath_brown_typeI_typeII_interval_dichotomy (D X : ℝ) (hD : 1 ≤ D) (hDX : D ^ 3 ≤ X)
    (xs : List ℝ) (hxs_ge : ∀ x ∈ xs, 1 ≤ x) (hxs_prod : xs.prod = X) :
    (∃ ys : List ℝ, ys.Sublist xs ∧ D ≤ ys.prod ∧ ys.prod ≤ X / D) ∨
      (∃ x ∈ xs, X / D < x) := by
  by_cases hbig : ∃ x ∈ xs, X / D < x
  · exact Or.inr hbig
  · left
    push Not at hbig
    have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD
    have hDM : D ^ 2 ≤ X / D := by
      rw [le_div_iff₀ hD_pos]
      nlinarith [hDX]
    have hD_le_X : D ≤ xs.prod := by
      rw [hxs_prod]
      have hD3 : D ≤ D ^ 3 := by nlinarith
      exact le_trans hD3 hDX
    exact exists_sublist_prod_mem_interval D (X / D) hD hDM xs
      (fun x hx => ⟨hxs_ge x hx, hbig x hx⟩) hD_le_X

/-- Rational-norm distribution level exponent `θ_rat(d) = 2 / (2d + 1)`. -/
noncomputable def ratNormTheta (d : ℕ) : ℝ :=
  2 / (2 * (d : ℝ) + 1)

/-- Stem-field sieve net multiplier `(1 / m) * ((1 / 2) / ratNormTheta m)`. -/
noncomputable def stemSieveMultiplier (m : ℕ) : ℝ :=
  (1 / (m : ℝ)) * ((1 / 2 : ℝ) / ratNormTheta m)

/-- Theorem 10: Rational-norm distribution level balance identity & stem-field multiplier bounds. -/
theorem rational_norm_distribution_level_and_stem_multiplier :
    (∀ d : ℕ, 1 ≤ d →
      ratNormTheta d = (1 - ratNormTheta d) * (2 / (2 * (d : ℝ) - 1))) ∧
    (∀ d : ℕ, 3 ≤ d → ratNormTheta d < 1 / 3) ∧
    (∀ m : ℕ, 2 ≤ m →
      stemSieveMultiplier m = (2 * (m : ℝ) + 1) / (4 * (m : ℝ)) ∧
        (1 / 2 : ℝ) < stemSieveMultiplier m ∧ stemSieveMultiplier m ≤ 5 / 8) ∧
    (∀ m : ℕ, 3 ≤ m → stemSieveMultiplier m < (Nat.totient m : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd
    have hd1 : (1 : ℝ) ≤ d := Nat.cast_le.mpr hd
    have h1 : 2 * (d : ℝ) + 1 ≠ 0 := by linarith
    have h2 : 2 * (d : ℝ) - 1 ≠ 0 := by linarith
    simp only [ratNormTheta]
    field_simp [h1, h2]
    ring
  · intro d hd
    have hd3 : (3 : ℝ) ≤ d := Nat.cast_le.mpr hd
    simp only [ratNormTheta]
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · intro m hm
    have hm2 : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm
    have hm0 : (m : ℝ) ≠ 0 := by linarith
    have h2m1 : 2 * (m : ℝ) + 1 ≠ 0 := by linarith
    have heq : stemSieveMultiplier m = (2 * (m : ℝ) + 1) / (4 * (m : ℝ)) := by
      simp only [stemSieveMultiplier, ratNormTheta]
      field_simp [hm0, h2m1]
      ring
    refine ⟨heq, ?_, ?_⟩
    · rw [heq, div_lt_div_iff₀ (by norm_num) (by linarith)]
      linarith
    · rw [heq, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
  · intro m hm
    have hm2 : 2 ≤ m := by omega
    have hlt1 : stemSieveMultiplier m ≤ 5 / 8 := by
      have hm2r : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm2
      have hm0 : (m : ℝ) ≠ 0 := by linarith
      have h2m1 : 2 * (m : ℝ) + 1 ≠ 0 := by linarith
      have heq : stemSieveMultiplier m = (2 * (m : ℝ) + 1) / (4 * (m : ℝ)) := by
        simp only [stemSieveMultiplier, ratNormTheta]
        field_simp [hm0, h2m1]
        ring
      rw [heq, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have htot_even : Even m.totient := Nat.totient_even (by omega)
    have htot_pos : 0 < m.totient := Nat.totient_pos.mpr (by omega)
    have htot_ge2 : 2 ≤ m.totient := by
      rcases htot_even with ⟨k, hk⟩
      omega
    have htot_ge2r : (2 : ℝ) ≤ m.totient := by exact_mod_cast htot_ge2
    linarith

private lemma odd_prime_factor_eq_sq_div {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (((p : ℝ) - 1) / ((p : ℝ) - 2) * (((p : ℝ) - 1) / (p : ℝ))) =
      (4 * (((p - 1) / 2 : ℕ) : ℝ) ^ 2) / (4 * (((p - 1) / 2 : ℕ) : ℝ) ^ 2 - 1) := by
  have hp_ne2 : p ≠ 2 := by omega
  have hodd : Odd p := hp.odd_of_ne_two hp_ne2
  set j := (p - 1) / 2
  have hj1 : 1 ≤ j := by omega
  have hp_eq : p = 2 * j + 1 := by
    rcases hodd with ⟨k, rfl⟩
    have : (2 * k + 1 - 1) / 2 = k := by omega
    simp [j, this]
  have hp_cast : (p : ℝ) = 2 * (j : ℝ) + 1 := by
    exact_mod_cast hp_eq
  have hj_real : (1 : ℝ) ≤ j := Nat.cast_le.mpr hj1
  have hden1 : (p : ℝ) - 2 ≠ 0 := by linarith
  have hden2 : (p : ℝ) ≠ 0 := by linarith
  have hden3 : 4 * (j : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  rw [hp_cast]
  have h1 : 2 * (j : ℝ) + 1 - 2 = 2 * (j : ℝ) - 1 := by ring
  have h2 : 2 * (j : ℝ) + 1 - 1 = 2 * (j : ℝ) := by ring
  have h3 : (2 * (j : ℝ) - 1) * (2 * (j : ℝ) + 1) = 4 * (j : ℝ) ^ 2 - 1 := by ring
  rw [h1, h2, _root_.div_mul_div_comm, h3]
  ring

private lemma real_one_le_prod {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 1 ≤ f x) : 1 ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs1 : 1 ≤ ∏ x ∈ s, f x := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    nlinarith

private lemma real_prod_le_prod_of_subset_of_one_le {α : Type*} [DecidableEq α]
    {s t : Finset α} {f : α → ℝ} (hst : s ⊆ t) (hf : ∀ x ∈ t, 1 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  rw [← Finset.prod_sdiff hst]
  have hs1 : 0 ≤ ∏ x ∈ s, f x := by
    refine Finset.prod_nonneg ?_
    intro x hx
    linarith [hf x (hst hx)]
  have hsdiff1 : 1 ≤ ∏ x ∈ t \ s, f x :=
    real_one_le_prod (t \ s) f (fun x hx => hf x (Finset.sdiff_subset hx))
  nlinarith

private lemma prod_Icc_sq_div_le (N : ℕ) (hN : 1 ≤ N) :
    (∏ j ∈ Finset.Icc 1 N, (4 * (j : ℝ) ^ 2) / (4 * (j : ℝ) ^ 2 - 1)) ≤
      (4 * (N : ℝ)) / (2 * (N : ℝ) + 1) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp [Finset.Icc_self]
    norm_num
  | succ k hk ih =>
    have hk_real : (1 : ℝ) ≤ k := Nat.cast_le.mpr hk
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.prod_insert hnot]
    have hterm_nn : 0 ≤ (4 * ((k + 1 : ℕ) : ℝ) ^ 2) / (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1) := by
      have hden : 0 < 4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1 := by
        push_cast
        nlinarith
      exact div_nonneg (by positivity) hden.le
    calc
      ((4 * ((k + 1 : ℕ) : ℝ) ^ 2) / (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1)) *
          ∏ j ∈ Finset.Icc 1 k, (4 * (j : ℝ) ^ 2) / (4 * (j : ℝ) ^ 2 - 1)
          ≤ ((4 * ((k + 1 : ℕ) : ℝ) ^ 2) / (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1)) *
              ((4 * (k : ℝ)) / (2 * (k : ℝ) + 1)) := by
            gcongr
      _ ≤ (4 * ((k + 1 : ℕ) : ℝ)) / (2 * ((k + 1 : ℕ) : ℝ) + 1) := by
            push_cast
            have hd1 : 0 < 4 * ((k : ℝ) + 1) ^ 2 - 1 := by nlinarith
            have hd2 : 0 < 2 * (k : ℝ) + 1 := by linarith
            have hd3 : 0 < 2 * ((k : ℝ) + 1) + 1 := by linarith
            have hmul_eq :
                4 * ((k : ℝ) + 1) ^ 2 / (4 * ((k : ℝ) + 1) ^ 2 - 1) * (4 * (k : ℝ) / (2 * (k : ℝ) + 1)) =
                  (4 * ((k : ℝ) + 1) ^ 2 * (4 * (k : ℝ))) / ((4 * ((k : ℝ) + 1) ^ 2 - 1) * (2 * (k : ℝ) + 1)) :=
              div_mul_div_comm _ _ _ _
            rw [hmul_eq, div_le_div_iff₀ (mul_pos hd1 hd2) hd3]
            have hpoly :
                (4 * ((k : ℝ) + 1)) * ((4 * ((k : ℝ) + 1) ^ 2 - 1) * (2 * (k : ℝ) + 1)) -
                  (4 * ((k : ℝ) + 1) ^ 2 * (4 * (k : ℝ))) * (2 * ((k : ℝ) + 1) + 1) =
                    4 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 3) := by ring
            nlinarith

/-- Theorem 11: Cyclotomic multiplier bound & uniform `< 2` flattening of odd-prime singular series spikes. -/
theorem cyclotomic_hecke_primorial_spike_flattening :
    (∀ m : ℕ, 2 ≤ m →
      (2 * (Nat.totient m : ℝ) + 1) / (4 * (m : ℝ)) ≤
        (3 / 4 : ℝ) * ((Nat.totient m : ℝ) / (m : ℝ))) ∧
    (∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 3 ≤ p) →
      (∏ p ∈ S, (((p : ℝ) - 1) / ((p : ℝ) - 2) * (((p : ℝ) - 1) / (p : ℝ)))) < 2) := by
  constructor
  · intro m hm
    have hm_pos : (0 : ℝ) < m := by
      have : 0 < m := by omega
      exact_mod_cast this
    have htot1 : (1 : ℝ) ≤ Nat.totient m := by
      have : 1 ≤ m.totient := Nat.totient_pos.mpr (by omega)
      exact_mod_cast this
    rw [show (3 / 4 : ℝ) * ((Nat.totient m : ℝ) / (m : ℝ)) =
      (3 * (Nat.totient m : ℝ)) / (4 * (m : ℝ)) by ring]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · intro S hS
    by_cases hS_empty : S = ∅
    · subst hS_empty
      norm_num
    · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
      let T := S.image (fun p => (p - 1) / 2)
      have hinj : Set.InjOn (fun p => (p - 1) / 2) (S : Set ℕ) := by
        intro p1 hp1 p2 hp2 heq
        have h1 := hS p1 hp1
        have h2 := hS p2 hp2
        have ho1 : Odd p1 := h1.1.odd_of_ne_two (by omega)
        have ho2 : Odd p2 := h2.1.odd_of_ne_two (by omega)
        rcases ho1 with ⟨k1, rfl⟩
        rcases ho2 with ⟨k2, rfl⟩
        have e1 : (2 * k1 + 1 - 1) / 2 = k1 := by omega
        have e2 : (2 * k2 + 1 - 1) / 2 = k2 := by omega
        dsimp only at heq
        rw [e1, e2] at heq
        rw [heq]
      have hprod_eq :
          (∏ p ∈ S, (((p : ℝ) - 1) / ((p : ℝ) - 2) * (((p : ℝ) - 1) / (p : ℝ)))) =
            ∏ j ∈ T, (4 * (j : ℝ) ^ 2) / (4 * (j : ℝ) ^ 2 - 1) := by
        calc
          ∏ p ∈ S, (((p : ℝ) - 1) / ((p : ℝ) - 2) * (((p : ℝ) - 1) / (p : ℝ)))
              = ∏ p ∈ S, (4 * (((p - 1) / 2 : ℕ) : ℝ) ^ 2) /
                  (4 * (((p - 1) / 2 : ℕ) : ℝ) ^ 2 - 1) := by
                refine Finset.prod_congr rfl ?_
                intro p hp
                exact odd_prime_factor_eq_sq_div (hS p hp).1 (hS p hp).2
          _ = ∏ j ∈ T, (4 * (j : ℝ) ^ 2) / (4 * (j : ℝ) ^ 2 - 1) := by
                symm
                exact Finset.prod_image hinj
      let N := T.sup id
      have hT_ne : T.Nonempty := hS_ne.image _
      have hT_sub : T ⊆ Finset.Icc 1 N := by
        intro j hj
        rw [Finset.mem_Icc]
        rcases Finset.mem_image.mp hj with ⟨p, hp, rfl⟩
        refine ⟨?_, Finset.le_sup (f := id) hj⟩
        have := (hS p hp).2
        omega
      have hN1 : 1 ≤ N := by
        rcases hT_ne with ⟨j0, hj0⟩
        have hj0_icc := hT_sub hj0
        rw [Finset.mem_Icc] at hj0_icc
        exact le_trans hj0_icc.1 hj0_icc.2
      have hge1 : ∀ j ∈ Finset.Icc 1 N, 1 ≤ (4 * (j : ℝ) ^ 2) / (4 * (j : ℝ) ^ 2 - 1) := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        have hj1 : (1 : ℝ) ≤ j := Nat.cast_le.mpr hj.1
        have hden : 0 < 4 * (j : ℝ) ^ 2 - 1 := by nlinarith
        rw [le_div_iff₀ hden]
        linarith
      have hprod_le :
          (∏ j ∈ T, (4 * (j : ℝ) ^ 2) / (4 * (j : ℝ) ^ 2 - 1)) ≤
            ∏ j ∈ Finset.Icc 1 N, (4 * (j : ℝ) ^ 2) / (4 * (j : ℝ) ^ 2 - 1) :=
        real_prod_le_prod_of_subset_of_one_le hT_sub hge1
      have hIcc_le := prod_Icc_sq_div_le N hN1
      have hlt2 : (4 * (N : ℝ)) / (2 * (N : ℝ) + 1) < 2 := by
        have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        rw [div_lt_iff₀ (by linarith)]
        linarith
      linarith

/-! ## Layer 5: Zero-Axiom Master Closure Theorem & Base-10 Instantiation -/

/-- Explicit zero-axiom `Prop` contract encapsulating the level-`s.level` rational series remainder
    and Kummer character oscillation error bound `≤ E`. -/
def RationalNormHeckeDispersionSpec (s : SelbergSieve) (m δ₂ : ℕ) {ι : Type*}
    (J_osc : Finset ι) (χ : ι → ℕ → ℝ) (E : ℝ) : Prop :=
  ((δ₂ : ℝ) / (m : ℝ)) *
    (∑ d ∈ (Nat.divisors s.prodPrimes).filter (fun d : ℕ => (d : ℝ) ≤ s.level),
      (3 : ℝ) ^ d.primeFactors.card * |s.rem d|) +
  (1 / (m : ℝ)) *
    ∑ j ∈ J_osc,
      ∑ d ∈ (Nat.divisors s.prodPrimes).filter (fun d : ℕ => (d : ℝ) ≤ s.level),
        (3 : ℝ) ^ d.primeFactors.card *
          |∑ n ∈ s.support, if d ∣ n then s.weights n * χ j n else 0| ≤ E

/-- Theorem 12: Zero-axiom master closure theorem for rational-norm Kummer–Selberg sieving. -/
theorem rational_norm_kummer_sieve_master_theorem
    (s : SelbergSieve) (m δ₂ : ℕ) (hm : 0 < m)
    (ind : ℕ → ℝ) (hind_nonneg : ∀ n ∈ s.support, 0 ≤ ind n)
    {ι : Type*} (J_osc : Finset ι) (χ : ι → ℕ → ℝ) (E : ℝ)
    (hind_decomp : ∀ n ∈ s.support,
      ind n = (δ₂ : ℝ) / (m : ℝ) + (1 / (m : ℝ)) * ∑ j ∈ J_osc, χ j n)
    (hspec : RationalNormHeckeDispersionSpec s m δ₂ J_osc χ E) :
    siftedKummerSum s.toBoundingSieve ind ≤
      ((δ₂ : ℝ) / (m : ℝ)) * (s.totalMass / selbergGainSum s) + E := by
  have hexch :=
    kummer_selberg_rational_norm_exchange_bound s m δ₂ hm ind hind_nonneg J_osc χ hind_decomp
  have hspec' :
      ((δ₂ : ℝ) / (m : ℝ)) *
        (∑ d ∈ (Nat.divisors s.prodPrimes).filter (fun d : ℕ => (d : ℝ) ≤ s.level),
          (3 : ℝ) ^ d.primeFactors.card * |s.rem d|) +
      (1 / (m : ℝ)) *
        ∑ j ∈ J_osc,
          ∑ d ∈ (Nat.divisors s.prodPrimes).filter (fun d : ℕ => (d : ℝ) ≤ s.level),
            (3 : ℝ) ^ d.primeFactors.card *
              |∑ n ∈ s.support, if d ∣ n then s.weights n * χ j n else 0| ≤ E := hspec
  linarith

/-- Explicit uniform `< (3/2) * δ₂ * B_base + E` bound after odd-prime singular-series spike
    flattening: when `1 / selbergGainSum s` pays the cyclotomic level-truncation penalty
    `(2 * φ(m) + 1) / 4` and `s.totalMass` carries the odd-prime singular-series spike
    `∏_{p ∈ S} (p - 1) / (p - 2)` with `(φ(m) : ℝ) / m ≤ ∏_{p ∈ S} (p - 1) / p`,
    the `(1 / m)` Kummer main-term factor annihilates both into the absolute constant `3 / 2`. -/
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
      ((3 / 2 : ℝ) * (δ₂ : ℝ)) * B_base + E := by
  have hm_pos : 0 < m := by omega
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hmaster :=
    rational_norm_kummer_sieve_master_theorem s m δ₂ hm_pos ind hind_nonneg J_osc χ E
      hind_decomp hspec
  have hflat := cyclotomic_hecke_primorial_spike_flattening
  have hcyc : (2 * (Nat.totient m : ℝ) + 1) / (4 * (m : ℝ)) ≤
      (3 / 4 : ℝ) * ((Nat.totient m : ℝ) / (m : ℝ)) := hflat.1 m hm
  have hprod_lt : (∏ p ∈ S, (((p : ℝ) - 1) / ((p : ℝ) - 2) * (((p : ℝ) - 1) / (p : ℝ)))) < 2 :=
    hflat.2 S hS
  have hspike_nn : 0 ≤ ∏ p ∈ S, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    refine Finset.prod_nonneg ?_
    intro p hp
    have hp3 : (3 : ℝ) ≤ p := Nat.cast_le.mpr (hS p hp).2
    exact div_nonneg (by linarith) (by linarith)
  have htot_nn : (0 : ℝ) ≤ Nat.totient m := Nat.cast_nonneg _
  have hdelta_nn : (0 : ℝ) ≤ δ₂ := Nat.cast_nonneg δ₂
  have h1 : (1 / (m : ℝ)) * (s.totalMass / selbergGainSum s) ≤ (3 / 2 : ℝ) * B_base := by
    have hstepA :
        (1 / (m : ℝ)) * (s.totalMass / selbergGainSum s) ≤
          B_base * ((2 * (Nat.totient m : ℝ) + 1) / (4 * (m : ℝ))) *
            ∏ p ∈ S, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
      have hdiv_nn : 0 ≤ (1 : ℝ) / (m : ℝ) := div_nonneg zero_le_one hm_r.le
      calc
        (1 / (m : ℝ)) * (s.totalMass / selbergGainSum s)
            ≤ (1 / (m : ℝ)) * (B_base * ((2 * (Nat.totient m : ℝ) + 1) / 4) *
                ∏ p ∈ S, (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
              gcongr
        _ = B_base * ((2 * (Nat.totient m : ℝ) + 1) / (4 * (m : ℝ))) *
              ∏ p ∈ S, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
              field_simp [hm_r.ne']
    have hstepB :
        ((2 * (Nat.totient m : ℝ) + 1) / (4 * (m : ℝ))) *
            ∏ p ∈ S, (((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤
          (3 / 4 : ℝ) * ∏ p ∈ S, (((p : ℝ) - 1) / ((p : ℝ) - 2) * (((p : ℝ) - 1) / (p : ℝ))) := by
      calc
        ((2 * (Nat.totient m : ℝ) + 1) / (4 * (m : ℝ))) *
            ∏ p ∈ S, (((p : ℝ) - 1) / ((p : ℝ) - 2))
            ≤ ((3 / 4 : ℝ) * ((Nat.totient m : ℝ) / (m : ℝ))) *
                ∏ p ∈ S, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
              gcongr
        _ ≤ ((3 / 4 : ℝ) * ∏ p ∈ S, (((p : ℝ) - 1) / (p : ℝ))) *
              ∏ p ∈ S, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
              gcongr
        _ = (3 / 4 : ℝ) *
              ((∏ p ∈ S, (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
                ∏ p ∈ S, (((p : ℝ) - 1) / (p : ℝ))) := by ring
        _ = (3 / 4 : ℝ) *
              ∏ p ∈ S, (((p : ℝ) - 1) / ((p : ℝ) - 2) * (((p : ℝ) - 1) / (p : ℝ))) := by
              rw [← Finset.prod_mul_distrib]
    have hstepC :
        (3 / 4 : ℝ) *
            ∏ p ∈ S, (((p : ℝ) - 1) / ((p : ℝ) - 2) * (((p : ℝ) - 1) / (p : ℝ))) ≤
          3 / 2 := by
      linarith [hprod_lt]
    calc
      (1 / (m : ℝ)) * (s.totalMass / selbergGainSum s)
          ≤ B_base * (((2 * (Nat.totient m : ℝ) + 1) / (4 * (m : ℝ))) *
              ∏ p ∈ S, (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
            linarith [hstepA]
      _ ≤ B_base * (3 / 2 : ℝ) := by
            gcongr
            exact le_trans hstepB hstepC
      _ = (3 / 2 : ℝ) * B_base := by ring
  have hscaled :
      ((δ₂ : ℝ) / (m : ℝ)) * (s.totalMass / selbergGainSum s) ≤
        ((3 / 2 : ℝ) * (δ₂ : ℝ)) * B_base := by
    calc
      ((δ₂ : ℝ) / (m : ℝ)) * (s.totalMass / selbergGainSum s)
          = (δ₂ : ℝ) * ((1 / (m : ℝ)) * (s.totalMass / selbergGainSum s)) := by ring
      _ ≤ (δ₂ : ℝ) * ((3 / 2 : ℝ) * B_base) := by gcongr
      _ = ((3 / 2 : ℝ) * (δ₂ : ℝ)) * B_base := by ring
  linarith [hmaster, hscaled]

/-- Base-ten (`a = 10`) specialization of the local stem-field dichotomy and tight `1 / m`
    Kummer–Selberg shifted-prime upper bound (zero custom axioms). -/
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
      (1 / (m : ℝ)) * (s.totalMass / selbergGainSum s) + E := by
  have hq : q.Prime := Fact.out
  have h10_ne : (10 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd10 : q ∣ 10 := (ZMod.natCast_eq_zero_iff 10 q).mp h0
    have hq_le : q ≤ 10 := Nat.le_of_dvd (by norm_num) hdvd10
    interval_cases q <;> simp_all [Nat.Prime]
    · exact absurd hq (by decide)
  refine ⟨h10_ne, stem_field_degree_one_root_dichotomy_real q m (by omega) hmq 10 h10_ne, ?_⟩
  have hind_nonneg : ∀ n ∈ s.support, (0 : ℝ) ≤ (if m ∣ e n then 1 else 0) := by
    intro n _
    split_ifs <;> norm_num
  have hind_decomp : ∀ n ∈ s.support,
      (if m ∣ e n then (1 : ℝ) else 0) =
        ((1 : ℕ) : ℝ) / (m : ℝ) +
          (1 / (m : ℝ)) * ∑ j ∈ Finset.Ico 1 m, (ζ ^ (j * e n)).re := by
    intro n _
    rw [← kummer_character_orthogonality_indicator_re (by omega) hζ (e n)]
    have hsplit_range : Finset.range m = insert 0 (Finset.Ico 1 m) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have h0_not : (0 : ℕ) ∉ Finset.Ico 1 m := by
      simp [Finset.mem_Ico]
    have hsum_split :
        ∑ j ∈ Finset.range m, ζ ^ (j * e n) =
          (1 : ℂ) + ∑ j ∈ Finset.Ico 1 m, ζ ^ (j * e n) := by
      rw [hsplit_range, Finset.sum_insert h0_not, zero_mul, pow_zero]
    have hdiv_re : ∀ z : ℂ, (z / (m : ℂ)).re = z.re / (m : ℝ) := by
      intro z
      have hcast : (m : ℂ) = ((m : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hsum_re :
        (∑ j ∈ Finset.Ico 1 m, ζ ^ (j * e n)).re =
          ∑ j ∈ Finset.Ico 1 m, (ζ ^ (j * e n)).re :=
      map_sum Complex.reAddGroupHom _ _
    rw [hsum_split, hdiv_re, Complex.add_re, Complex.one_re, hsum_re]
    push_cast
    ring
  have hmaster :=
    rational_norm_kummer_sieve_master_theorem s m 1 (by omega)
      (fun n => if m ∣ e n then (1 : ℝ) else 0) hind_nonneg
      (Finset.Ico 1 m) (fun j n => (ζ ^ (j * e n)).re) E hind_decomp hspec
  simpa using hmaster

end RationalNormKummerSieve
