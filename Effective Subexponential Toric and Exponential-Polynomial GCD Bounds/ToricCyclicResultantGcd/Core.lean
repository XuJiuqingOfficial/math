/-
Copyright (c) 2026 Yanze Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yanze Zhang
-/
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.Basic

/-!
# ToricCyclicResultantGcd.Core

Standalone mechanized Lean 4.36.0 + Mathlib v4.36.0 library establishing effective subexponential
greatest common divisor upper bounds for moving exponential polynomials, box-supported toric sums,
multivariate polynomial evaluations on toric orbits, and non-unit quadratic Lucas sequences
(zero `sorry`, zero custom `axiom`, zero `native_decide`, zero external `Prop` hypotheses):

1. **Layer 1**: Simultaneous modular Dirichlet pigeonhole approximation (`dirichletBound`,
   `dirichletBound_spec`, `dirichletBound_le_rpow`, `exists_simultaneous_mod_approx`);
2. **Layer 2**: `D × D` integer `a`-circulant resultant matrix (`cyclicResultantMatrix`,
   `cyclicResultantMatrix_dvd_det`, `cyclicResultantMatrix_det_ne_zero_of_unique_padic_min`,
   `cyclicResultantMatrix_det_natAbs_bound`);
3. **Layer 3**: Finite `ℓ`-adic valuation-collision carry-merging induction (`carryMergeHeight`,
   `carryMergeHeight_le_rpow`, `exists_collision_free_carry_merge`) and effective subexponential
   GCD bounds (`toric_box_coprime_gcd_bound`, `multivariate_toric_gcd_bound`,
   `moving_exp_poly_gcd_bound_coprime`, `moving_exp_poly_gcd_bound_general`);
4. **Layer 4**: Perfect-power base and composite-exponent sharpness counterexamples
   (`perfect_power_base_binomial_exponential_gcd`, `composite_exponent_binomial_exponential_gcd`)
   and quadratic Lucas sequence dichotomy over `QuadRing P_L Q_L` (`quadNorm_mul`,
   `quadratic_lucas_nonunit_homog_gcd_bound`, `quadratic_lucas_unit_torus_exponential_breakdown`);
5. **Layer 5**: Base-10 repunit `(10^p - 1) / 9` specialization bounding arbitrary-weight
   exponential collisions (`base_ten_repunit_eliminates_arbitrary_weight_collisions`).
-/

namespace ToricCyclicResultantGcd

open Finset
open scoped Matrix

/-! ## Layer 1: Simultaneous Modular Dirichlet Pigeonhole Approximation -/

private lemma dirichletBound_exists (p d : ℕ) : ∃ B : ℕ, p ^ d < (B + 1) ^ (d + 1) := by
  refine ⟨p ^ d, ?_⟩
  have h1 : 1 ≤ p ^ d + 1 := Nat.succ_le_succ (Nat.zero_le _)
  calc
    p ^ d < p ^ d + 1 := Nat.lt_succ_self _
    _ = (p ^ d + 1) ^ 1 := (pow_one _).symm
    _ ≤ (p ^ d + 1) ^ (d + 1) := Nat.pow_le_pow_right h1 (Nat.succ_pos d)

/-- `dirichletBound p d` is the least `B : ℕ` satisfying `p ^ d < (B + 1) ^ (d + 1)`,
matching `⌊p ^ (d / (d + 1))⌋` for `p ≥ 2` and `d ≥ 1`. -/
noncomputable def dirichletBound (p d : ℕ) : ℕ :=
  Nat.find (dirichletBound_exists p d)

theorem dirichletBound_spec {p d : ℕ} (hp : 2 ≤ p) (_hd : 1 ≤ d) :
    dirichletBound p d ^ (d + 1) ≤ p ^ d ∧
      p ^ d < (dirichletBound p d + 1) ^ (d + 1) ∧
      1 ≤ dirichletBound p d ∧
      dirichletBound p d < p := by
  classical
  set B := dirichletBound p d
  have hlt : p ^ d < (B + 1) ^ (d + 1) := Nat.find_spec (dirichletBound_exists p d)
  have hB_pos : 1 ≤ B := by
    by_contra h0
    have hBz : B = 0 := Nat.eq_zero_of_not_pos h0
    rw [hBz, zero_add, one_pow] at hlt
    have hp1 : 1 ≤ p ^ d := Nat.one_le_pow d p (by omega)
    omega
  have hle : B ^ (d + 1) ≤ p ^ d := by
    have hpred : B - 1 < B := Nat.sub_lt hB_pos Nat.one_pos
    have hnot := Nat.find_min (dirichletBound_exists p d) hpred
    rw [Nat.sub_add_cancel hB_pos] at hnot
    exact Nat.le_of_not_lt hnot
  have hB_lt : B < p := by
    by_contra hpB
    have hpB' : p ≤ B := Nat.le_of_not_lt hpB
    have h1 : p ^ (d + 1) ≤ B ^ (d + 1) := Nat.pow_le_pow_left hpB' (d + 1)
    have h2 : p ^ d < p ^ (d + 1) := by
      have hp_pos : 0 < p ^ d := pow_pos (by omega) d
      calc
        p ^ d = p ^ d * 1 := (mul_one _).symm
        _ < p ^ d * p := Nat.mul_lt_mul_of_pos_left (by omega) hp_pos
        _ = p ^ (d + 1) := (pow_succ _ _).symm
    omega
  exact ⟨hle, hlt, hB_pos, hB_lt⟩

theorem dirichletBound_le_rpow {p d : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) :
    (dirichletBound p d : ℝ) ≤ (p : ℝ) ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) := by
  have hspec := dirichletBound_spec hp hd
  have hpow : ((dirichletBound p d : ℝ) ^ (d + 1 : ℕ)) ≤ (p : ℝ) ^ (d : ℕ) := by
    exact_mod_cast hspec.1
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
  have hB_nonneg : (0 : ℝ) ≤ (dirichletBound p d : ℝ) := Nat.cast_nonneg _
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg _
  have h1 : ((dirichletBound p d : ℝ) ^ ((d + 1 : ℕ) : ℝ)) ≤ (p : ℝ) ^ (d : ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_natCast]
    exact hpow
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hB_nonneg _) h1 (inv_nonneg.mpr hd1_pos.le)
  rw [← Real.rpow_mul hB_nonneg, mul_inv_cancel₀ hd1_pos.ne', Real.rpow_one] at h2
  rw [← Real.rpow_mul hp_nonneg] at h2
  simpa [div_eq_mul_inv] using h2

theorem exists_simultaneous_mod_approx {p d : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) (u : Fin d → ℤ) :
    ∃ D : ℕ, 1 ≤ D ∧ D ≤ dirichletBound p d ∧
      ∃ E : Fin d → ℤ, (∀ i : Fin d, (E i).natAbs ≤ dirichletBound p d) ∧
        ∀ i : Fin d, (p : ℤ) ∣ (D : ℤ) * u i - E i := by
  classical
  have : NeZero p := ⟨by omega⟩
  set B := dirichletBound p d
  have hspec := dirichletBound_spec hp hd
  have hcard : Fintype.card (Fin d → ZMod p) <
      Fintype.card (Fin (B + 1) × (Fin d → Fin (B + 1))) := by
    simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, ZMod.card, Finset.prod_const,
      Finset.card_univ]
    rw [← pow_succ']
    exact hspec.2.1
  let f : Fin (B + 1) × (Fin d → Fin (B + 1)) → (Fin d → ZMod p) :=
    fun xy i => (xy.1.1 : ZMod p) * (u i : ZMod p) - ((xy.2 i).1 : ZMod p)
  obtain ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hx_ne : x₁ ≠ x₂ := by
    intro hxeq
    apply hne
    refine Prod.ext hxeq (funext fun i => ?_)
    have hi := congrFun hfeq i
    simp only [f, hxeq] at hi
    have hy : ((y₁ i).1 : ZMod p) = ((y₂ i).1 : ZMod p) := by
      linear_combination -hi
    have h1_lt : (y₁ i).1 < p := lt_of_le_of_lt (Nat.le_of_lt_succ (y₁ i).2) hspec.2.2.2
    have h2_lt : (y₂ i).1 < p := lt_of_le_of_lt (Nat.le_of_lt_succ (y₂ i).2) hspec.2.2.2
    have hv := congrArg ZMod.val hy
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h1_lt, Nat.mod_eq_of_lt h2_lt] at hv
    exact Fin.ext hv
  have hswap : ∀ (a₁ a₂ : Fin (B + 1)) (b₁ b₂ : Fin d → Fin (B + 1)),
      a₁.1 < a₂.1 →
      (∀ i, (a₁.1 : ZMod p) * (u i : ZMod p) - ((b₁ i).1 : ZMod p) =
            (a₂.1 : ZMod p) * (u i : ZMod p) - ((b₂ i).1 : ZMod p)) →
      ∃ D : ℕ, 1 ≤ D ∧ D ≤ B ∧ ∃ E : Fin d → ℤ, (∀ i, (E i).natAbs ≤ B) ∧
        ∀ i, (p : ℤ) ∣ (D : ℤ) * u i - E i := by
    intro a₁ a₂ b₁ b₂ ha hfeq'
    refine ⟨a₂.1 - a₁.1, Nat.sub_pos_of_lt ha, ?_, fun i => ((b₂ i).1 : ℤ) - (b₁ i).1, ?_, ?_⟩
    · exact le_trans (Nat.sub_le _ _) (Nat.le_of_lt_succ a₂.2)
    · intro i
      have h1 : (b₁ i).1 ≤ B := Nat.le_of_lt_succ (b₁ i).2
      have h2 : (b₂ i).1 ≤ B := Nat.le_of_lt_succ (b₂ i).2
      dsimp only
      zify
      rw [abs_le]
      constructor <;> omega
    · intro i
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hi := hfeq' i
      push_cast [Nat.cast_sub ha.le]
      linear_combination -hi
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hx_ne) with hlt | hgt
  · exact hswap x₁ x₂ y₁ y₂ hlt (fun i => congrFun hfeq i)
  · exact hswap x₂ x₁ y₂ y₁ hgt (fun i => (congrFun hfeq i).symm)

/-! ## Layer 2: Cyclic `a`-Circulant Resultant Matrix `M_R` -/

/-- The `D × D` `a`-circulant resultant matrix associated to `B(X) = ∑ r, b r * X^r`
modulo `X^D - a`. Entry `(i, j)` is `b (i - j)` if `j ≤ i`, and `a * b (i + D - j)` if `i < j`. -/
def cyclicResultantMatrix (a : ℤ) (D : ℕ) (b : Fin D → ℤ) : Matrix (Fin D) (Fin D) ℤ :=
  Matrix.of fun i j =>
    if h : j.1 ≤ i.1 then b ⟨i.1 - j.1, by omega⟩
    else a * b ⟨i.1 + D - j.1, by omega⟩

private def cyclicShiftEquiv {D : ℕ} (hD : 0 < D) (r : Fin D) : Equiv.Perm (Fin D) where
  toFun j := ⟨(j.1 + r.1) % D, Nat.mod_lt _ hD⟩
  invFun j := ⟨(j.1 + D - r.1) % D, Nat.mod_lt _ hD⟩
  left_inv j := by
    ext
    dsimp only
    have hj := j.isLt
    have hr := r.isLt
    by_cases h : j.1 + r.1 < D
    · rw [Nat.mod_eq_of_lt h, show j.1 + r.1 + D - r.1 = j.1 + D by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · have hge : D ≤ j.1 + r.1 := Nat.le_of_not_lt h
      have hlt : j.1 + r.1 - D < D := by omega
      rw [show j.1 + r.1 = (j.1 + r.1 - D) + D by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hlt, show j.1 + r.1 - D + D - r.1 = j.1 by omega,
        Nat.mod_eq_of_lt hj]
  right_inv j := by
    ext
    dsimp only
    have hj := j.isLt
    have hr := r.isLt
    by_cases h : j.1 < r.1
    · have hlt : j.1 + D - r.1 < D := by omega
      rw [Nat.mod_eq_of_lt hlt, show j.1 + D - r.1 + r.1 = j.1 + D by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · have hge : r.1 ≤ j.1 := Nat.le_of_not_lt h
      have hlt : j.1 - r.1 < D := by omega
      rw [show j.1 + D - r.1 = (j.1 - r.1) + D by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hlt, show j.1 - r.1 + r.1 = j.1 by omega,
        Nat.mod_eq_of_lt hj]

private lemma cyclicResultantMatrix_shift {a : ℤ} {D : ℕ} (hD : 0 < D) (b : Fin D → ℤ)
    (i r : Fin D) :
    cyclicResultantMatrix a D b (cyclicShiftEquiv hD i r) i =
      (if i.1 + r.1 < D then 1 else a) * b r := by
  have hi := i.isLt
  have hr := r.isLt
  simp only [cyclicShiftEquiv, Equiv.coe_fn_mk, cyclicResultantMatrix, Matrix.of_apply]
  by_cases hsum : i.1 + r.1 < D
  · have hmod : (r.1 + i.1) % D = i.1 + r.1 := by rw [Nat.add_comm, Nat.mod_eq_of_lt hsum]
    have hle : i.1 ≤ (r.1 + i.1) % D := by omega
    simp only [hle, ↓reduceDIte, hsum, ↓reduceIte, one_mul]
    congr 1
    ext
    dsimp only
    omega
  · have hge : D ≤ i.1 + r.1 := Nat.le_of_not_lt hsum
    have hmod : (r.1 + i.1) % D = i.1 + r.1 - D := by
      conv_lhs =>
        rw [show r.1 + i.1 = (i.1 + r.1 - D) + D by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    have hlt_i : ¬ i.1 ≤ (r.1 + i.1) % D := by omega
    simp only [hlt_i, ↓reduceDIte, hsum, ↓reduceIte]
    congr 2
    ext
    dsimp only
    omega

theorem cyclicResultantMatrix_dvd_det {a : ℤ} {D : ℕ} (hD : 1 ≤ D) (b : Fin D → ℤ)
    {N θ g : ℤ} (hN : N ∣ θ ^ D - a) (hgN : g ∣ N)
    (hgB : g ∣ ∑ r : Fin D, b r * θ ^ r.1) :
    g ∣ (cyclicResultantMatrix a D b).det := by
  classical
  let M : Matrix (Fin D) (Fin D) ℤ := cyclicResultantMatrix a D b
  let v : Fin D → ℤ := fun j => θ ^ j.1
  have hga : g ∣ θ ^ D - a := hgN.trans hN
  have hmul_row : ∀ i : Fin D, g ∣ (Mᵀ *ᵥ v) i := by
    intro i
    have hreidx : (Mᵀ *ᵥ v) i = ∑ r : Fin D,
        M (cyclicShiftEquiv (by omega) i r) i *
          θ ^ (cyclicShiftEquiv (by omega) i r).1 := by
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, v]
      exact (Equiv.sum_comp (cyclicShiftEquiv (by omega) i)
        (fun j => M j i * θ ^ j.1)).symm
    rw [hreidx]
    have hterm : ∀ r : Fin D,
        g ∣ M (cyclicShiftEquiv (by omega) i r) i *
          θ ^ (cyclicShiftEquiv (by omega) i r).1 - θ ^ i.1 * (b r * θ ^ r.1) := by
      intro r
      have hi := i.isLt
      have hr := r.isLt
      change g ∣ cyclicResultantMatrix a D b (cyclicShiftEquiv (by omega) i r) i *
          θ ^ (cyclicShiftEquiv (by omega) i r).1 - θ ^ i.1 * (b r * θ ^ r.1)
      rw [cyclicResultantMatrix_shift (by omega) b i r]
      dsimp only [cyclicShiftEquiv, Equiv.coe_fn_mk]
      by_cases hsum : i.1 + r.1 < D
      · have hmod : (r.1 + i.1) % D = i.1 + r.1 := by rw [Nat.add_comm, Nat.mod_eq_of_lt hsum]
        simp only [hsum, ↓reduceIte, hmod, one_mul, pow_add]
        have hz : b r * (θ ^ i.1 * θ ^ r.1) - θ ^ i.1 * (b r * θ ^ r.1) = 0 := by ring
        rw [hz]
        exact dvd_zero g
      · have hge : D ≤ i.1 + r.1 := Nat.le_of_not_lt hsum
        have hmod : (r.1 + i.1) % D = i.1 + r.1 - D := by
          conv_lhs =>
            rw [show r.1 + i.1 = (i.1 + r.1 - D) + D by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
        simp only [hsum, ↓reduceIte, hmod]
        have hpow : θ ^ D * θ ^ (i.1 + r.1 - D) = θ ^ i.1 * θ ^ r.1 := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
        have hdiff : a * b r * θ ^ (i.1 + r.1 - D) - θ ^ i.1 * (b r * θ ^ r.1) =
            -(b r * θ ^ (i.1 + r.1 - D) * (θ ^ D - a)) := by
          calc
            a * b r * θ ^ (i.1 + r.1 - D) - θ ^ i.1 * (b r * θ ^ r.1)
                = a * b r * θ ^ (i.1 + r.1 - D) - b r * (θ ^ D * θ ^ (i.1 + r.1 - D)) := by
              rw [hpow]; ring
            _ = -(b r * θ ^ (i.1 + r.1 - D) * (θ ^ D - a)) := by ring
        rw [hdiff]
        exact dvd_neg.mpr (dvd_mul_of_dvd_right hga _)
    have hsum_dvd : g ∣ ∑ r : Fin D,
        (M (cyclicShiftEquiv (by omega) i r) i *
          θ ^ (cyclicShiftEquiv (by omega) i r).1 - θ ^ i.1 * (b r * θ ^ r.1)) :=
      Finset.dvd_sum (fun r _ => hterm r)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_dvd
    have hmul_dvd : g ∣ θ ^ i.1 * ∑ r : Fin D, b r * θ ^ r.1 := dvd_mul_of_dvd_right hgB _
    have hsum_eq : (∑ r : Fin D, M (cyclicShiftEquiv (by omega) i r) i *
          θ ^ (cyclicShiftEquiv (by omega) i r).1) =
        (∑ r : Fin D, M (cyclicShiftEquiv (by omega) i r) i *
          θ ^ (cyclicShiftEquiv (by omega) i r).1 - θ ^ i.1 * ∑ r : Fin D, b r * θ ^ r.1) +
        θ ^ i.1 * ∑ r : Fin D, b r * θ ^ r.1 := (sub_add_cancel _ _).symm
    rw [hsum_eq]
    exact dvd_add hsum_dvd hmul_dvd
  let i0 : Fin D := ⟨0, hD⟩
  have hadj : (Mᵀ.adjugate *ᵥ (Mᵀ *ᵥ v)) i0 = M.det := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    simp [v, i0]
  rw [← hadj, Matrix.mulVec]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hmul_row i) _

private lemma cyclicResultantMatrix_entry_eq {a : ℤ} {D : ℕ} (b : Fin D → ℤ) (i j : Fin D) :
    cyclicResultantMatrix a D b i j =
      (if i.1 < j.1 then a else 1) *
        b (if h : j.1 ≤ i.1 then ⟨i.1 - j.1, by omega⟩ else ⟨i.1 + D - j.1, by omega⟩) := by
  by_cases h : j.1 ≤ i.1
  · have hnot : ¬ i.1 < j.1 := by omega
    simp only [cyclicResultantMatrix, Matrix.of_apply, h, ↓reduceDIte, hnot, ↓reduceIte, one_mul]
  · have hlt : i.1 < j.1 := by omega
    simp only [cyclicResultantMatrix, Matrix.of_apply, h, ↓reduceDIte, hlt, ↓reduceIte]

private lemma padicValInt_pow_eq {ℓ : ℕ} [Fact ℓ.Prime] {a : ℤ} (k : ℕ) (ha : a ≠ 0) :
    padicValInt ℓ (a ^ k) = k * padicValInt ℓ a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', padicValInt.mul ha (pow_ne_zero k ha), ih]
    ring

private lemma padicValInt_prod_eq {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValInt ℓ (∏ i ∈ s, f i) = ∑ i ∈ s, padicValInt ℓ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hx_nz : f x ≠ 0 := hf x (Finset.mem_insert_self x s)
    have hs_nz : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod_nz : (∏ i ∈ s, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs_nz
    rw [Finset.prod_insert hx, Finset.sum_insert hx, padicValInt.mul hx_nz hprod_nz, ih hs_nz]

theorem cyclicResultantMatrix_det_ne_zero_of_unique_padic_min
    {ℓ : ℕ} [Fact ℓ.Prime] {a : ℤ} {D : ℕ} (b : Fin D → ℤ)
    (ha0 : a ≠ 0) (_ha_val : 1 ≤ padicValInt ℓ a)
    (rStar : Fin D) (hb_star : b rStar ≠ 0)
    (hmin : ∀ r : Fin D, r ≠ rStar → b r ≠ 0 →
      D * padicValInt ℓ (b rStar) + padicValInt ℓ a * rStar.1 <
        D * padicValInt ℓ (b r) + padicValInt ℓ a * r.1) :
    (cyclicResultantMatrix a D b).det ≠ 0 := by
  classical
  have hD : 0 < D := Fin.pos rStar
  let M : Matrix (Fin D) (Fin D) ℤ := cyclicResultantMatrix a D b
  let W : Fin D → ℕ := fun r => D * padicValInt ℓ (b r) + padicValInt ℓ a * r.1
  set WStar : ℕ := W rStar
  let rOf : Equiv.Perm (Fin D) → Fin D → Fin D := fun σ j =>
    if h : j.1 ≤ (σ j).1 then ⟨(σ j).1 - j.1, by omega⟩ else ⟨(σ j).1 + D - j.1, by omega⟩
  let σStar := cyclicShiftEquiv hD rStar
  have hrStar : ∀ j : Fin D, rOf σStar j = rStar := by
    intro j
    have hj := j.isLt
    have hr := rStar.isLt
    simp only [rOf, σStar, cyclicShiftEquiv, Equiv.coe_fn_mk]
    by_cases hsum : j.1 + rStar.1 < D
    · have hmod : (j.1 + rStar.1) % D = j.1 + rStar.1 := Nat.mod_eq_of_lt hsum
      have hle : j.1 ≤ (j.1 + rStar.1) % D := by omega
      simp only [hle, ↓reduceDIte]
      ext; dsimp only; omega
    · have hge : D ≤ j.1 + rStar.1 := Nat.le_of_not_lt hsum
      have hmod : (j.1 + rStar.1) % D = j.1 + rStar.1 - D := by
        conv_lhs =>
          rw [show j.1 + rStar.1 = (j.1 + rStar.1 - D) + D by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
      have hlt_j : ¬ j.1 ≤ (j.1 + rStar.1) % D := by omega
      simp only [hlt_j, ↓reduceDIte]
      ext; dsimp only; omega
  have hr_inj : ∀ σ : Equiv.Perm (Fin D), (∀ j, rOf σ j = rStar) → σ = σStar := by
    intro σ hσ
    ext j
    have hσj := (σ j).isLt
    have hj_lt := j.isLt
    have hr_lt := rStar.isLt
    have hj := congrArg Fin.val (hσ j)
    simp only [σStar, cyclicShiftEquiv, Equiv.coe_fn_mk]
    by_cases hle : j.1 ≤ (σ j).1
    · simp only [rOf, hle, ↓reduceDIte] at hj
      have h1 : (σ j).1 = j.1 + rStar.1 := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    · simp only [rOf, hle, ↓reduceDIte] at hj
      have hlt_j : (σ j).1 < j.1 := Nat.lt_of_not_ge hle
      have h1 : j.1 + rStar.1 = (σ j).1 + D := by omega
      conv_rhs =>
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hσj]
  have hsum_rOf : ∀ σ : Equiv.Perm (Fin D),
      ∑ j : Fin D, (rOf σ j).1 =
        (Finset.univ.filter (fun j : Fin D => (σ j).1 < j.1)).card * D := by
    intro σ
    have hZ : ((∑ j : Fin D, (rOf σ j).1 : ℕ) : ℤ) =
        ∑ j : Fin D, (((σ j).1 : ℤ) - (j.1 : ℤ) + if (σ j).1 < j.1 then (D : ℤ) else 0) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [rOf]
      split_ifs with h1 h2 h2
      · omega
      · rw [Nat.cast_sub h1]; ring
      · rw [Nat.cast_sub (by omega), Nat.cast_add]; ring
      · omega
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Equiv.sum_comp σ (fun j : Fin D => (j.1 : ℤ)),
      sub_self, zero_add, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul] at hZ
    exact_mod_cast hZ
  have hprod_val : ∀ σ : Equiv.Perm (Fin D),
      (∀ j, b (rOf σ j) ≠ 0) →
      D * padicValInt ℓ (∏ j : Fin D, M (σ j) j) = ∑ j : Fin D, W (rOf σ j) := by
    intro σ hb_nz
    let k := (Finset.univ.filter (fun j : Fin D => (σ j).1 < j.1)).card
    have hprod_eq : ∏ j : Fin D, M (σ j) j = a ^ k * ∏ j : Fin D, b (rOf σ j) := by
      have hM : ∀ j : Fin D, M (σ j) j =
          (if (σ j).1 < j.1 then a else 1) * b (rOf σ j) := fun j => by
        simpa [M, rOf] using cyclicResultantMatrix_entry_eq b (σ j) j
      simp_rw [hM, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one,
        mul_one, Finset.prod_const]
      rfl
    have hprod_b_nz : (∏ j : Fin D, b (rOf σ j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => hb_nz j
    have ha_k_nz : a ^ k ≠ 0 := pow_ne_zero k ha0
    rw [hprod_eq, padicValInt.mul ha_k_nz hprod_b_nz, padicValInt_pow_eq k ha0,
      padicValInt_prod_eq Finset.univ (fun j => b (rOf σ j)) (fun j _ => hb_nz j),
      mul_add, ← mul_assoc, mul_comm D k, ← hsum_rOf σ, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [W]
    ring
  rw [Matrix.det_apply]
  simp_rw [Units.smul_def, zsmul_eq_mul]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ σStar)]
  set term : Equiv.Perm (Fin D) → ℤ := fun σ => (Equiv.Perm.sign σ : ℤ) * ∏ j : Fin D, M (σ j) j
  have hstar_ndvd : ¬ ((ℓ : ℤ) ^ (WStar + 1) ∣ term σStar) := by
    have hb_all : ∀ j : Fin D, b (rOf σStar j) ≠ 0 := fun j => by rw [hrStar j]; exact hb_star
    have hval_eq : D * padicValInt ℓ (∏ j : Fin D, M (σStar j) j) = D * WStar := by
      rw [hprod_val σStar hb_all]
      have hsumW : ∑ j : Fin D, W (rOf σStar j) = ∑ _j : Fin D, WStar :=
        Finset.sum_congr rfl fun j _ => by rw [hrStar j]
      rw [hsumW, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hval_star : padicValInt ℓ (∏ j : Fin D, M (σStar j) j) = WStar :=
      Nat.eq_of_mul_eq_mul_left hD hval_eq
    have hprod_nz : (∏ j : Fin D, M (σStar j) j) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      rw [show M (σStar j) j = (if (σStar j).1 < j.1 then a else 1) * b (rOf σStar j) from
        by simpa [M, rOf] using cyclicResultantMatrix_entry_eq b (σStar j) j]
      refine mul_ne_zero ?_ (hb_all j)
      split_ifs <;> [exact ha0; exact one_ne_zero]
    intro hdvd
    have hsign_unit : IsUnit (Equiv.Perm.sign σStar : ℤ) := Units.isUnit _
    have hdvd_prod : (ℓ : ℤ) ^ (WStar + 1) ∣ ∏ j : Fin D, M (σStar j) j :=
      (IsUnit.dvd_mul_left hsign_unit).mp hdvd
    rw [padicValInt_dvd_iff] at hdvd_prod
    rcases hdvd_prod with h0 | hle
    · exact hprod_nz h0
    · rw [hval_star] at hle
      omega
  have hother_dvd : ∀ σ ∈ Finset.univ.erase σStar, (ℓ : ℤ) ^ (WStar + 1) ∣ term σ := by
    intro σ hσ_mem
    have hσ_ne : σ ≠ σStar := (Finset.mem_erase.mp hσ_mem).1
    by_cases hb_all : ∀ j : Fin D, b (rOf σ j) ≠ 0
    · have hne_j : ∃ j₀ : Fin D, rOf σ j₀ ≠ rStar := by
        by_contra hall
        push Not at hall
        exact hσ_ne (hr_inj σ hall)
      obtain ⟨j₀, hj₀⟩ := hne_j
      have hle_all : ∀ j : Fin D, WStar ≤ W (rOf σ j) := fun j => by
        by_cases hj : rOf σ j = rStar
        · rw [hj]
        · exact (hmin (rOf σ j) hj (hb_all j)).le
      have hlt_j0 : WStar < W (rOf σ j₀) := hmin (rOf σ j₀) hj₀ (hb_all j₀)
      have hsum_lt : D * WStar < ∑ j : Fin D, W (rOf σ j) := by
        have h1 : (∑ _j : Fin D, WStar) < ∑ j : Fin D, W (rOf σ j) :=
          Finset.sum_lt_sum (fun j _ => hle_all j) ⟨j₀, Finset.mem_univ j₀, hlt_j0⟩
        simpa [Finset.sum_const, Finset.card_univ, smul_eq_mul] using h1
      rw [← hprod_val σ hb_all] at hsum_lt
      have hval_lt : WStar < padicValInt ℓ (∏ j : Fin D, M (σ j) j) :=
        Nat.lt_of_mul_lt_mul_left hsum_lt
      have hdvd_prod : (ℓ : ℤ) ^ (WStar + 1) ∣ ∏ j : Fin D, M (σ j) j := by
        rw [padicValInt_dvd_iff]
        exact Or.inr hval_lt
      exact dvd_mul_of_dvd_right hdvd_prod _
    · push Not at hb_all
      obtain ⟨j₀, hj₀⟩ := hb_all
      have hprod_zero : (∏ j : Fin D, M (σ j) j) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        rw [show M (σ j₀) j₀ = (if (σ j₀).1 < j₀.1 then a else 1) * b (rOf σ j₀) from
          by simpa [M, rOf] using cyclicResultantMatrix_entry_eq b (σ j₀) j₀, hj₀, mul_zero]
      simp [term, hprod_zero]
  have hsum_dvd : (ℓ : ℤ) ^ (WStar + 1) ∣ ∑ σ ∈ Finset.univ.erase σStar, term σ :=
    Finset.dvd_sum hother_dvd
  intro hdet0
  apply hstar_ndvd
  have hneg : term σStar = -(∑ σ ∈ Finset.univ.erase σStar, term σ) := by
    change term σStar + ∑ σ ∈ Finset.univ.erase σStar, term σ = 0 at hdet0
    linarith
  rw [hneg]
  exact dvd_neg.mpr hsum_dvd

private lemma prod_le_pow_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (C : ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfC : ∀ i ∈ s, f i ≤ C) :
    ∏ i ∈ s, f i ≤ C ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, pow_succ']
    have hx0 : 0 ≤ f x := hf0 x (Finset.mem_insert_self x s)
    have hxC : f x ≤ C := hfC x (Finset.mem_insert_self x s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have hs_le := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfC i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hxC hs_le hs0 (hx0.trans hxC)

theorem cyclicResultantMatrix_det_natAbs_bound
    {ι : Type*} [DecidableEq ι] (U : Finset ι) (m : ι → ℕ) (c : ι → ℤ)
    {a D H M_span : ℕ} (ha : 1 ≤ a) (hD : 1 ≤ D)
    (hm : ∀ ν ∈ U, m ν ≤ M_span)
    (hc : ∀ ν ∈ U, (c ν).natAbs ≤ H) :
    (cyclicResultantMatrix (a : ℤ) D
      (fun r : Fin D => ∑ ν ∈ U with m ν % D = r.1, c ν * (a : ℤ) ^ (m ν / D))).det.natAbs ≤
      (U.card * H) ^ D * a ^ M_span := by
  classical
  set b : Fin D → ℤ := fun r => ∑ ν ∈ U with m ν % D = r.1, c ν * (a : ℤ) ^ (m ν / D)
  let M : Matrix (Fin D) (Fin D) ℤ := cyclicResultantMatrix (a : ℤ) D b
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  let w : Fin D → Fin D → ℝ := fun i j => (a : ℝ) ^ (((i.1 : ℝ) - (j.1 : ℝ)) / (D : ℝ))
  have hw_nonneg : ∀ i j, 0 ≤ w i j := fun i j => (Real.rpow_pos_of_pos ha_pos _).le
  have hw_perm_prod : ∀ σ : Equiv.Perm (Fin D), (∏ j : Fin D, w (σ j) j) = 1 := by
    intro σ
    simp only [w]
    rw [← Real.rpow_sum_of_pos ha_pos]
    have hsum0 : (∑ j : Fin D, (((σ j).1 : ℝ) - (j.1 : ℝ)) / (D : ℝ)) = 0 := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib,
        Equiv.sum_comp σ (fun j : Fin D => (j.1 : ℝ)), sub_self, zero_mul]
    rw [hsum0, Real.rpow_zero]
  have hdet_le : |(M.det : ℝ)| ≤ ∏ j : Fin D, ∑ i : Fin D, |(M i j : ℝ)| * w i j := by
    rw [Matrix.det_apply]
    simp_rw [Units.smul_def, zsmul_eq_mul]
    rw [Int.cast_sum]
    calc
      |∑ σ : Equiv.Perm (Fin D), (((Equiv.Perm.sign σ : ℤ) * ∏ j : Fin D, M (σ j) j : ℤ) : ℝ)|
          ≤ ∑ σ : Equiv.Perm (Fin D),
              |(((Equiv.Perm.sign σ : ℤ) * ∏ j : Fin D, M (σ j) j : ℤ) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ σ : Equiv.Perm (Fin D), ∏ j : Fin D, |(M (σ j) j : ℝ)| * w (σ j) j := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [Int.cast_mul, abs_mul, hsign, one_mul, Int.cast_prod,
          Finset.abs_prod, Finset.prod_mul_distrib, hw_perm_prod σ, mul_one]
      _ = ∑ f ∈ (Finset.univ : Finset (Equiv.Perm (Fin D))).image
            (fun σ : Equiv.Perm (Fin D) => (σ : Fin D → Fin D)),
            ∏ j : Fin D, |(M (f j) j : ℝ)| * w (f j) j := by
        symm
        exact Finset.sum_image (f := fun f : Fin D → Fin D =>
          ∏ j : Fin D, |(M (f j) j : ℝ)| * w (f j) j)
          (fun σ₁ _ σ₂ _ h => Equiv.ext (congrFun h))
      _ ≤ ∑ f : Fin D → Fin D, ∏ j : Fin D, |(M (f j) j : ℝ)| * w (f j) j := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
        intro f _ _
        exact Finset.prod_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hw_nonneg _ _)
      _ = ∏ j : Fin D, ∑ i : Fin D, |(M i j : ℝ)| * w i j := by
        exact (Fintype.prod_sum (fun j i => |(M i j : ℝ)| * w i j)).symm
  have hcol_le : ∀ j : Fin D,
      ∑ i : Fin D, |(M i j : ℝ)| * w i j ≤
        (U.card * H : ℝ) * (a : ℝ) ^ ((M_span : ℝ) / (D : ℝ)) := by
    intro j
    have hreidx : ∑ i : Fin D, |(M i j : ℝ)| * w i j =
        ∑ r : Fin D,
          |(M (cyclicShiftEquiv (by omega) j r) j : ℝ)| *
            w (cyclicShiftEquiv (by omega) j r) j := by
      exact (Equiv.sum_comp (cyclicShiftEquiv (by omega) j)
        (fun i => |(M i j : ℝ)| * w i j)).symm
    rw [hreidx]
    have hterm_eq : ∀ r : Fin D,
        |(M (cyclicShiftEquiv (by omega) j r) j : ℝ)| *
          w (cyclicShiftEquiv (by omega) j r) j =
          |(b r : ℝ)| * (a : ℝ) ^ ((r.1 : ℝ) / (D : ℝ)) := by
      intro r
      have hj := j.isLt
      have hr := r.isLt
      change |(cyclicResultantMatrix (a : ℤ) D b (cyclicShiftEquiv (by omega) j r) j : ℝ)| *
        w (cyclicShiftEquiv (by omega) j r) j = |(b r : ℝ)| * (a : ℝ) ^ ((r.1 : ℝ) / (D : ℝ))
      rw [cyclicResultantMatrix_shift (by omega) b j r]
      dsimp only [cyclicShiftEquiv, Equiv.coe_fn_mk, w]
      by_cases hsum : j.1 + r.1 < D
      · have hmod : (r.1 + j.1) % D = j.1 + r.1 := by rw [Nat.add_comm, Nat.mod_eq_of_lt hsum]
        simp only [hsum, ↓reduceIte, one_mul, hmod]
        rw [Nat.cast_add]
        ring_nf
      · have hge : D ≤ j.1 + r.1 := Nat.le_of_not_lt hsum
        have hmod : (r.1 + j.1) % D = j.1 + r.1 - D := by
          conv_lhs =>
            rw [show r.1 + j.1 = (j.1 + r.1 - D) + D by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
        simp only [hsum, ↓reduceIte, hmod, Int.cast_mul, Int.cast_natCast, abs_mul]
        rw [abs_of_nonneg (a := (a : ℝ)) (Nat.cast_nonneg a)]
        have hexp : (((j.1 + r.1 - D : ℕ) : ℝ) - (j.1 : ℝ)) / (D : ℝ) =
            (r.1 : ℝ) / (D : ℝ) - 1 := by
          rw [Nat.cast_sub hge, Nat.cast_add]
          field_simp [hD_pos.ne']
          ring
        rw [hexp, Real.rpow_sub ha_pos, Real.rpow_one]
        field_simp [ha_pos.ne']
    simp_rw [hterm_eq]
    have hbucket_le : ∀ r : Fin D,
        |(b r : ℝ)| * (a : ℝ) ^ ((r.1 : ℝ) / (D : ℝ)) ≤
          ∑ ν ∈ U with m ν % D = r.1, (H : ℝ) * (a : ℝ) ^ ((M_span : ℝ) / (D : ℝ)) := by
      intro r
      have hb_abs : |(b r : ℝ)| ≤
          ∑ ν ∈ U with m ν % D = r.1, (H : ℝ) * (a : ℝ) ^ (m ν / D : ℕ) := by
        simp only [b, Int.cast_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν hν => ?_)
        have hνU : ν ∈ U := (Finset.mem_filter.mp hν).1
        rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, abs_mul, abs_pow]
        rw [abs_of_nonneg (a := (a : ℝ)) (Nat.cast_nonneg a)]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg a) _)
        have hHc : (c ν).natAbs ≤ H := hc ν hνU
        have h1 : |(c ν : ℝ)| = ((c ν).natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [h1]
        exact_mod_cast hHc
      calc
        |(b r : ℝ)| * (a : ℝ) ^ ((r.1 : ℝ) / (D : ℝ))
            ≤ (∑ ν ∈ U with m ν % D = r.1, (H : ℝ) * (a : ℝ) ^ (m ν / D : ℕ)) *
                (a : ℝ) ^ ((r.1 : ℝ) / (D : ℝ)) :=
          mul_le_mul_of_nonneg_right hb_abs (Real.rpow_pos_of_pos ha_pos _).le
        _ = ∑ ν ∈ U with m ν % D = r.1,
              (H : ℝ) * ((a : ℝ) ^ (m ν / D : ℕ) * (a : ℝ) ^ ((r.1 : ℝ) / (D : ℝ))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ν _ => by ring
        _ ≤ ∑ ν ∈ U with m ν % D = r.1, (H : ℝ) * (a : ℝ) ^ ((M_span : ℝ) / (D : ℝ)) := by
          refine Finset.sum_le_sum fun ν hν => ?_
          have hνU : ν ∈ U := (Finset.mem_filter.mp hν).1
          have hmod : m ν % D = r.1 := (Finset.mem_filter.mp hν).2
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg H)
          have ha_pow : (a : ℝ) ^ (m ν / D : ℕ) = (a : ℝ) ^ ((m ν / D : ℕ) : ℝ) :=
            (Real.rpow_natCast (a : ℝ) _).symm
          rw [ha_pow, ← Real.rpow_add ha_pos]
          refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ha) ?_
          have hdiv : D * (m ν / D) + r.1 = m ν := by
            rw [← hmod]
            exact Nat.div_add_mod (m ν) D
          have hdivR : ((m ν / D : ℕ) : ℝ) + (r.1 : ℝ) / (D : ℝ) = (m ν : ℝ) / (D : ℝ) := by
            have hZ : ((D : ℝ) * ((m ν / D : ℕ) : ℝ) + (r.1 : ℝ)) = (m ν : ℝ) := by
              exact_mod_cast hdiv
            field_simp [hD_pos.ne']
            linarith
          rw [hdivR]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hm ν hνU) hD_pos.le
    calc
      ∑ r : Fin D, |(b r : ℝ)| * (a : ℝ) ^ ((r.1 : ℝ) / (D : ℝ))
          ≤ ∑ r : Fin D, ∑ ν ∈ U with m ν % D = r.1,
              (H : ℝ) * (a : ℝ) ^ ((M_span : ℝ) / (D : ℝ)) := Finset.sum_le_sum fun r _ => hbucket_le r
      _ = ∑ ν ∈ U, (H : ℝ) * (a : ℝ) ^ ((M_span : ℝ) / (D : ℝ)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun ν => (⟨m ν % D, Nat.mod_lt _ hD⟩ : Fin D))
          (t := (Finset.univ : Finset (Fin D))) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun r _ => ?_
        refine Finset.sum_congr (by ext ν; simp [Fin.ext_iff]) (fun _ _ => rfl)
      _ = (U.card * H : ℝ) * (a : ℝ) ^ ((M_span : ℝ) / (D : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hreal_bound : ((M.det.natAbs : ℕ) : ℝ) ≤ (((U.card * H) ^ D * a ^ M_span : ℕ) : ℝ) := by
    have hnat : ((M.det.natAbs : ℕ) : ℝ) = |(M.det : ℝ)| := by
      rw [← Int.cast_natCast M.det.natAbs, ← Int.abs_eq_natAbs, Int.cast_abs]
    rw [hnat]
    refine hdet_le.trans ?_
    calc
      ∏ j : Fin D, ∑ i : Fin D, |(M i j : ℝ)| * w i j
          ≤ ((U.card * H : ℝ) * (a : ℝ) ^ ((M_span : ℝ) / (D : ℝ))) ^ (Finset.univ : Finset (Fin D)).card :=
        prod_le_pow_of_nonneg Finset.univ _ _
          (fun j _ => Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hw_nonneg i j))
          (fun j _ => hcol_le j)
      _ = ((U.card * H : ℝ) * (a : ℝ) ^ ((M_span : ℝ) / (D : ℝ))) ^ D := by
        simp
      _ = ((U.card * H : ℝ) ^ D) * ((a : ℝ) ^ ((M_span : ℝ) / (D : ℝ))) ^ (D : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((a : ℝ) ^ ((M_span : ℝ) / (D : ℝ))) D]
      _ = ((U.card * H : ℝ) ^ D) * (a : ℝ) ^ (M_span : ℝ) := by
        rw [← Real.rpow_mul ha_pos.le, div_mul_cancel₀ _ hD_pos.ne']
      _ = (((U.card * H) ^ D * a ^ M_span : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        push_cast
        ring
  exact_mod_cast hreal_bound

/-! ## Layer 3: Carry-Merge Induction and Core Subexponential GCD Theorems (Theorems 1–3) -/

/-- One carry-merge height update step `H ↦ H * a ^ (Nat.log ℓ H) + H`. -/
def carryMergeStep (a ℓ H : ℕ) : ℕ :=
  H * a ^ (Nat.log ℓ H) + H

/-- Recursive coefficient height bound after `k` carry-merge steps. -/
def carryMergeHeight (a ℓ H : ℕ) : ℕ → ℕ
  | 0 => H
  | k + 1 => carryMergeStep a ℓ (carryMergeHeight a ℓ H k)

private lemma carryMergeStep_mono {a ℓ H₁ H₂ : ℕ} (ha : 1 ≤ a) (hH : H₁ ≤ H₂) :
    carryMergeStep a ℓ H₁ ≤ carryMergeStep a ℓ H₂ := by
  unfold carryMergeStep
  have hlog : Nat.log ℓ H₁ ≤ Nat.log ℓ H₂ := Nat.log_mono_right hH
  have hpow : a ^ Nat.log ℓ H₁ ≤ a ^ Nat.log ℓ H₂ := Nat.pow_le_pow_right ha hlog
  exact Nat.add_le_add (Nat.mul_le_mul hH hpow) hH

private lemma carryMergeHeight_pos {a ℓ H : ℕ} (hH : 1 ≤ H) (k : ℕ) :
    1 ≤ carryMergeHeight a ℓ H k := by
  induction k with
  | zero => exact hH
  | succ k ih =>
    simp only [carryMergeHeight, carryMergeStep]
    omega

private lemma carryMergeHeight_mono {a ℓ H : ℕ} (_ha : 1 ≤ a) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    carryMergeHeight a ℓ H k₁ ≤ carryMergeHeight a ℓ H k₂ := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih =>
    refine ih.trans ?_
    simp only [carryMergeHeight, carryMergeStep]
    exact Nat.le_add_left _ _

private lemma carryMergeHeight_succ_eq_step {a ℓ H k : ℕ} :
    carryMergeHeight a ℓ (carryMergeStep a ℓ H) k = carryMergeHeight a ℓ H (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change carryMergeStep a ℓ (carryMergeHeight a ℓ (carryMergeStep a ℓ H) k) =
      carryMergeStep a ℓ (carryMergeHeight a ℓ H (k + 1))
    rw [ih]

theorem carryMergeHeight_le_rpow {a ℓ H k : ℕ} (ha : 2 ≤ a) (hℓ : Nat.Prime ℓ)
    (hval : padicValInt ℓ (a : ℤ) = 1) (hH : 1 ≤ H) :
    (carryMergeHeight a ℓ H k : ℝ) ≤
      (2 * H : ℝ) ^ ((1 + Real.log (a : ℝ) / Real.log (ℓ : ℝ)) ^ k) := by
  have : Fact (Nat.Prime ℓ) := ⟨hℓ⟩
  have hℓ_ge2 : 2 ≤ ℓ := hℓ.two_le
  have hℓ_dvd : ℓ ∣ a := by
    have h1 : (ℓ : ℤ) ^ 1 ∣ (a : ℤ) := by
      rw [← hval]
      exact padicValInt_dvd (a : ℤ)
    exact Int.ofNat_dvd.mp (by simpa using h1)
  have hℓ_le_a : ℓ ≤ a := Nat.le_of_dvd (by omega) hℓ_dvd
  have hℓ_gt1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 1 < ℓ)
  have ha_gt1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 1 < a)
  have hlogℓ_pos : 0 < Real.log (ℓ : ℝ) := Real.log_pos hℓ_gt1
  have hlog_le : Real.log (ℓ : ℝ) ≤ Real.log (a : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hℓ_le_a)
  set α : ℝ := Real.log (a : ℝ) / Real.log (ℓ : ℝ)
  have hα_ge1 : 1 ≤ α := (one_le_div hlogℓ_pos).mpr hlog_le
  have hstrong : ∀ m : ℕ, 2 * (carryMergeHeight a ℓ H m : ℝ) ≤
      (2 * H : ℝ) ^ ((1 + α) ^ m) := by
    intro m
    induction m with
    | zero =>
      simp [carryMergeHeight]
    | succ m ih =>
      set H_m := carryMergeHeight a ℓ H m
      have hHm_pos : 1 ≤ H_m := carryMergeHeight_pos hH m
      have hHm_R_ge1 : (1 : ℝ) ≤ (H_m : ℝ) := by exact_mod_cast hHm_pos
      have hpow_le : (ℓ : ℝ) ^ (Nat.log ℓ H_m : ℕ) ≤ (H_m : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self ℓ (by omega : H_m ≠ 0)
      have hlog_m : ((Nat.log ℓ H_m : ℕ) : ℝ) ≤ Real.log (H_m : ℝ) / Real.log (ℓ : ℝ) := by
        rw [le_div_iff₀ hlogℓ_pos]
        have hlog_pow := Real.log_le_log (pow_pos (by positivity) _) hpow_le
        simpa [Real.log_pow] using hlog_pow
      have hapow_le : (a : ℝ) ^ (Nat.log ℓ H_m : ℕ) ≤ (H_m : ℝ) ^ α := by
        rw [← Real.rpow_natCast (a : ℝ)]
        calc
          (a : ℝ) ^ ((Nat.log ℓ H_m : ℕ) : ℝ)
              ≤ (a : ℝ) ^ (Real.log (H_m : ℝ) / Real.log (ℓ : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le ha_gt1.le hlog_m
          _ = (H_m : ℝ) ^ α := by
            rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity)]
            congr 1
            simp only [α]
            ring
      have h1_le_Hmα : (1 : ℝ) ≤ (H_m : ℝ) ^ α :=
        Real.one_le_rpow hHm_R_ge1 (by linarith)
      have hstep_le : (carryMergeHeight a ℓ H (m + 1) : ℝ) ≤ 2 * (H_m : ℝ) ^ (1 + α) := by
        change ((H_m * a ^ Nat.log ℓ H_m + H_m : ℕ) : ℝ) ≤ 2 * (H_m : ℝ) ^ (1 + α)
        push_cast
        have hadd1 : (H_m : ℝ) * (a : ℝ) ^ (Nat.log ℓ H_m : ℕ) + (H_m : ℝ) ≤
            (H_m : ℝ) * (H_m : ℝ) ^ α + (H_m : ℝ) * (H_m : ℝ) ^ α := by
          refine add_le_add (mul_le_mul_of_nonneg_left hapow_le (by positivity)) ?_
          simpa using mul_le_mul_of_nonneg_left h1_le_Hmα (by positivity : (0 : ℝ) ≤ H_m)
        rw [← two_mul] at hadd1
        refine hadd1.trans_eq ?_
        rw [Real.rpow_add (by positivity : (0 : ℝ) < H_m), Real.rpow_one]
      have h4_le : (4 : ℝ) ≤ (2 : ℝ) ^ (1 + α) := by
        calc
          (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
          _ ≤ (2 : ℝ) ^ (1 + α) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      calc
        2 * (carryMergeHeight a ℓ H (m + 1) : ℝ)
            ≤ 4 * (H_m : ℝ) ^ (1 + α) := by linarith
        _ ≤ (2 : ℝ) ^ (1 + α) * (H_m : ℝ) ^ (1 + α) :=
          mul_le_mul_of_nonneg_right h4_le (Real.rpow_nonneg (by positivity) _)
        _ = (2 * (H_m : ℝ)) ^ (1 + α) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
        _ ≤ ((2 * H : ℝ) ^ ((1 + α) ^ m)) ^ (1 + α) :=
          Real.rpow_le_rpow (by positivity) ih (by linarith)
        _ = (2 * H : ℝ) ^ ((1 + α) ^ (m + 1)) := by
          rw [← Real.rpow_mul (by positivity), pow_succ]
  have hk := hstrong k
  have hnonneg : (0 : ℝ) ≤ (carryMergeHeight a ℓ H k : ℝ) := Nat.cast_nonneg _
  linarith

private lemma pow_modEq_pow_sub_one_of_modEq {a p x y : ℕ} (_hp : 1 ≤ p)
    (hxy : (x : ℤ) ≡ (y : ℤ) [ZMOD p]) :
    (a : ℤ) ^ x ≡ (a : ℤ) ^ y [ZMOD (a : ℤ) ^ p - 1] := by
  have hbase : (a : ℤ) ^ p ≡ 1 [ZMOD (a : ℤ) ^ p - 1] :=
    Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
  have haux : ∀ u v : ℕ, u ≤ v → (u : ℤ) ≡ (v : ℤ) [ZMOD p] →
      (a : ℤ) ^ u ≡ (a : ℤ) ^ v [ZMOD (a : ℤ) ^ p - 1] := by
    intro u v huv hmod
    rw [Int.modEq_iff_dvd] at hmod
    have hdvd : (p : ℤ) ∣ ((v - u : ℕ) : ℤ) := by
      rw [Nat.cast_sub huv]
      exact hmod
    have hdvdN : p ∣ v - u := Int.ofNat_dvd.mp hdvd
    obtain ⟨k, hk⟩ := hdvdN
    have hv : v = u + p * k := by omega
    rw [hv, pow_add, pow_mul]
    simpa [one_pow, mul_one] using ((Int.ModEq.refl ((a : ℤ) ^ u)).mul (hbase.pow k)).symm
  rcases le_total x y with hxy_le | hyx_le
  · exact haux x y hxy_le hxy
  · exact (haux y x hyx_le hxy.symm).symm

private lemma int_gcd_mul_left_of_coprime {a b c : ℤ} (h : IsCoprime a c) :
    Int.gcd (a * b) c = Int.gcd b c := by
  refine Nat.dvd_antisymm ?_ ?_
  · have hd1 : ((Int.gcd (a * b) c : ℕ) : ℤ) ∣ a * b := Int.gcd_dvd_left _ _
    have hd2 : ((Int.gcd (a * b) c : ℕ) : ℤ) ∣ c := Int.gcd_dvd_right _ _
    have hcop : IsCoprime a ((Int.gcd (a * b) c : ℕ) : ℤ) := h.of_isCoprime_of_dvd_right hd2
    exact Int.dvd_gcd (hcop.symm.dvd_of_dvd_mul_left hd1) hd2
  · exact Int.dvd_gcd (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _) (Int.gcd_dvd_right _ _)

private lemma int_gcd_eq_of_modEq {a b m : ℤ} (h : a ≡ b [ZMOD m]) :
    Int.gcd a m = Int.gcd b m := by
  refine Nat.dvd_antisymm ?_ ?_
  · have hd1 : ((Int.gcd a m : ℕ) : ℤ) ∣ a := Int.gcd_dvd_left _ _
    have hd2 : ((Int.gcd a m : ℕ) : ℤ) ∣ m := Int.gcd_dvd_right _ _
    exact Int.dvd_gcd (((h.of_dvd hd2).dvd_iff).mp hd1) hd2
  · have hd1 : ((Int.gcd b m : ℕ) : ℤ) ∣ b := Int.gcd_dvd_left _ _
    have hd2 : ((Int.gcd b m : ℕ) : ℤ) ∣ m := Int.gcd_dvd_right _ _
    exact Int.dvd_gcd (((h.of_dvd hd2).dvd_iff).mpr hd1) hd2

private lemma exists_collision_free_carry_merge_aux
    {ι : Type*} [DecidableEq ι] {a ℓ p : ℕ}
    (ha : 2 ≤ a) (hℓ : Nat.Prime ℓ) (hp : Nat.Prime p) (exp : ι → ℕ) :
    ∀ (n H : ℕ) (U : Finset ι) (c : ι → ℤ),
      U.card ≤ n → 1 ≤ H →
      (∀ ν ∈ U, c ν ≠ 0 ∧ (c ν).natAbs ≤ H) →
      ¬ ((a : ℤ) ^ p - 1 ∣ ∑ ν ∈ U, c ν * (a : ℤ) ^ (exp ν)) →
      ∃ U' : Finset ι, U'.Nonempty ∧ U' ⊆ U ∧
        ∃ c' : ι → ℤ,
          (∀ ν ∈ U', c' ν ≠ 0 ∧ (c' ν).natAbs ≤ carryMergeHeight a ℓ H (U.card - 1)) ∧
          (∀ ν₁ ∈ U', ∀ ν₂ ∈ U', ν₁ ≠ ν₂ →
            ((exp ν₁ : ℤ) - (exp ν₂ : ℤ) : ZMod p) ≠
              ((padicValInt ℓ (c' ν₂) : ℤ) - (padicValInt ℓ (c' ν₁) : ℤ) : ZMod p)) ∧
          (∑ ν ∈ U', c' ν * (a : ℤ) ^ (exp ν)) ≡
            (∑ ν ∈ U, c ν * (a : ℤ) ^ (exp ν)) [ZMOD ((a : ℤ) ^ p - 1)] := by
  have : Fact (Nat.Prime ℓ) := ⟨hℓ⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro H U c hcard hH hc hne
    have hU_ne : U.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      subst h0
      exact hne (by simp)
    by_cases hcf : ∀ ν₁ ∈ U, ∀ ν₂ ∈ U, ν₁ ≠ ν₂ →
        ((exp ν₁ : ℤ) - (exp ν₂ : ℤ) : ZMod p) ≠
          ((padicValInt ℓ (c ν₂) : ℤ) - (padicValInt ℓ (c ν₁) : ℤ) : ZMod p)
    · refine ⟨U, hU_ne, Subset.rfl, c, fun ν hν => ⟨(hc ν hν).1, ?_⟩, hcf, Int.ModEq.refl _⟩
      exact (hc ν hν).2.trans (carryMergeHeight_mono (by omega : 1 ≤ a) (Nat.zero_le _))
    · push Not at hcf
      obtain ⟨μ₁, hμ₁, μ₂, hμ₂, hμ_ne, hcol⟩ := hcf
      have hmerge : ∀ ν₁ ∈ U, ∀ ν₂ ∈ U, ν₁ ≠ ν₂ →
          padicValInt ℓ (c ν₁) ≤ padicValInt ℓ (c ν₂) →
          ((exp ν₁ : ℤ) - (exp ν₂ : ℤ) : ZMod p) =
            ((padicValInt ℓ (c ν₂) : ℤ) - (padicValInt ℓ (c ν₁) : ℤ) : ZMod p) →
          ∃ U' : Finset ι, U'.Nonempty ∧ U' ⊆ U ∧
            ∃ c' : ι → ℤ,
              (∀ ν ∈ U', c' ν ≠ 0 ∧ (c' ν).natAbs ≤ carryMergeHeight a ℓ H (U.card - 1)) ∧
              (∀ ν₁ ∈ U', ∀ ν₂ ∈ U', ν₁ ≠ ν₂ →
                ((exp ν₁ : ℤ) - (exp ν₂ : ℤ) : ZMod p) ≠
                  ((padicValInt ℓ (c' ν₂) : ℤ) - (padicValInt ℓ (c' ν₁) : ℤ) : ZMod p)) ∧
              (∑ ν ∈ U', c' ν * (a : ℤ) ^ (exp ν)) ≡
                (∑ ν ∈ U, c ν * (a : ℤ) ^ (exp ν)) [ZMOD ((a : ℤ) ^ p - 1)] := by
        intro ν₁ hν₁ ν₂ hν₂ hne_ν hval_le hcol_ν
        set δ : ℕ := padicValInt ℓ (c ν₂) - padicValInt ℓ (c ν₁)
        have hpow_dvd : (ℓ : ℤ) ^ padicValInt ℓ (c ν₂) ∣ c ν₂ := padicValInt_dvd _
        have hpow_le_H : ℓ ^ padicValInt ℓ (c ν₂) ≤ H := by
          have hd : ℓ ^ padicValInt ℓ (c ν₂) ∣ (c ν₂).natAbs := by
            exact_mod_cast (Int.dvd_natAbs.mpr hpow_dvd)
          have hpos : 0 < (c ν₂).natAbs := Int.natAbs_pos.mpr (hc ν₂ hν₂).1
          exact (Nat.le_of_dvd hpos hd).trans (hc ν₂ hν₂).2
        have hv2_le_log : padicValInt ℓ (c ν₂) ≤ Nat.log ℓ H :=
          Nat.le_log_of_pow_le hℓ.one_lt hpow_le_H
        have hδ_le : δ ≤ Nat.log ℓ H := le_trans (Nat.sub_le _ _) hv2_le_log
        have hexp_mod : (exp ν₁ : ℤ) ≡ (exp ν₂ + δ : ℕ) [ZMOD p] := by
          rw [← ZMod.intCast_eq_intCast_iff, Nat.cast_add, Nat.cast_sub hval_le]
          push_cast
          simp only [Int.cast_natCast] at hcol_ν ⊢
          linear_combination hcol_ν
        have hapow_mod : (a : ℤ) ^ exp ν₁ ≡ (a : ℤ) ^ (exp ν₂ + δ) [ZMOD (a : ℤ) ^ p - 1] :=
          pow_modEq_pow_sub_one_of_modEq hp.one_le hexp_mod
        set c_new : ℤ := c ν₁ * (a : ℤ) ^ δ + c ν₂
        have hc_new_le : c_new.natAbs ≤ carryMergeStep a ℓ H := by
          have h1 : (c ν₁ * (a : ℤ) ^ δ).natAbs ≤ H * a ^ Nat.log ℓ H := by
            rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
            exact Nat.mul_le_mul (hc ν₁ hν₁).2 (Nat.pow_le_pow_right (by omega) hδ_le)
          have h2 : (c ν₂).natAbs ≤ H := (hc ν₂ hν₂).2
          exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add h1 h2)
        have hsum_split : ∑ ν ∈ U, c ν * (a : ℤ) ^ exp ν =
            c ν₁ * (a : ℤ) ^ exp ν₁ + c ν₂ * (a : ℤ) ^ exp ν₂ +
              ∑ ν ∈ (U.erase ν₁).erase ν₂, c ν * (a : ℤ) ^ exp ν := by
          rw [← Finset.add_sum_erase U _ hν₁]
          have hν₂' : ν₂ ∈ U.erase ν₁ := Finset.mem_erase.mpr ⟨hne_ν.symm, hν₂⟩
          rw [← Finset.add_sum_erase (U.erase ν₁) _ hν₂']
          ring
        have hpair_mod : c ν₁ * (a : ℤ) ^ exp ν₁ + c ν₂ * (a : ℤ) ^ exp ν₂ ≡
            c_new * (a : ℤ) ^ exp ν₂ [ZMOD (a : ℤ) ^ p - 1] := by
          have h1 := ((Int.ModEq.refl (c ν₁)).mul hapow_mod).add_right (c ν₂ * (a : ℤ) ^ exp ν₂)
          have h2 : c ν₁ * (a : ℤ) ^ (exp ν₂ + δ) + c ν₂ * (a : ℤ) ^ exp ν₂ =
              c_new * (a : ℤ) ^ exp ν₂ := by
            rw [pow_add]
            simp only [c_new]
            ring
          rwa [h2] at h1
        by_cases hc0 : c_new = 0
        · let U₁ := (U.erase ν₁).erase ν₂
          have hU₁_sub : U₁ ⊆ U := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
          have hU₁_card : U₁.card < U.card := by
            have h1 : U₁.card < (U.erase ν₁).card :=
              Finset.card_erase_lt_of_mem (Finset.mem_erase.mpr ⟨hne_ν.symm, hν₂⟩)
            exact h1.trans (Finset.card_erase_lt_of_mem hν₁)
          have hsum_mod : (∑ ν ∈ U₁, c ν * (a : ℤ) ^ exp ν) ≡
              (∑ ν ∈ U, c ν * (a : ℤ) ^ exp ν) [ZMOD (a : ℤ) ^ p - 1] := by
            rw [hsum_split]
            have h0 := hpair_mod.add_right (∑ ν ∈ U₁, c ν * (a : ℤ) ^ exp ν)
            rw [hc0, zero_mul, zero_add] at h0
            exact h0.symm
          have hne₁ : ¬ ((a : ℤ) ^ p - 1 ∣ ∑ ν ∈ U₁, c ν * (a : ℤ) ^ exp ν) := by
            intro hdvd
            apply hne
            exact (hsum_mod.dvd_iff).mp hdvd
          have hU₁_ne : U₁.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro h0
            apply hne₁
            simp [h0]
          obtain ⟨U', hU'_ne, hU'_sub, c', hc', hcf', hU'_mod⟩ :=
            ih U₁.card (lt_of_lt_of_le hU₁_card hcard) (carryMergeStep a ℓ H) U₁ c le_rfl
              (carryMergeHeight_pos hH 1)
              (fun ν hν => ⟨(hc ν (hU₁_sub hν)).1, (hc ν (hU₁_sub hν)).2.trans (Nat.le_add_left _ _)⟩)
              hne₁
          refine ⟨U', hU'_ne, hU'_sub.trans hU₁_sub, c', fun ν hν => ⟨(hc' ν hν).1, ?_⟩, hcf',
            hU'_mod.trans hsum_mod⟩
          have hle1 : U₁.card - 1 + 1 ≤ U.card - 1 := by
            have := hU₁_ne.card_pos
            omega
          refine (hc' ν hν).2.trans ?_
          rw [carryMergeHeight_succ_eq_step]
          exact carryMergeHeight_mono (by omega) hle1
        · let U₁ := U.erase ν₁
          let c₁ : ι → ℤ := Function.update c ν₂ c_new
          have hU₁_sub : U₁ ⊆ U := Finset.erase_subset _ _
          have hU₁_card : U₁.card < U.card := Finset.card_erase_lt_of_mem hν₁
          have hc₁ : ∀ ν ∈ U₁, c₁ ν ≠ 0 ∧ (c₁ ν).natAbs ≤ carryMergeStep a ℓ H := by
            intro ν hν
            by_cases h2 : ν = ν₂
            · subst h2
              simp [c₁, hc0, hc_new_le]
            · simp only [c₁, Function.update_of_ne h2]
              exact ⟨(hc ν (hU₁_sub hν)).1, (hc ν (hU₁_sub hν)).2.trans (Nat.le_add_left _ _)⟩
          have hsum_mod : (∑ ν ∈ U₁, c₁ ν * (a : ℤ) ^ exp ν) ≡
              (∑ ν ∈ U, c ν * (a : ℤ) ^ exp ν) [ZMOD (a : ℤ) ^ p - 1] := by
            have hν₂' : ν₂ ∈ U₁ := Finset.mem_erase.mpr ⟨hne_ν.symm, hν₂⟩
            rw [← Finset.add_sum_erase U₁ _ hν₂', hsum_split]
            have hc₁_ν₂ : c₁ ν₂ = c_new := Function.update_self _ _ _
            have hrest : ∑ ν ∈ U₁.erase ν₂, c₁ ν * (a : ℤ) ^ exp ν =
                ∑ ν ∈ (U.erase ν₁).erase ν₂, c ν * (a : ℤ) ^ exp ν := by
              refine Finset.sum_congr rfl fun ν hν => ?_
              have hne2 : ν ≠ ν₂ := (Finset.mem_erase.mp hν).1
              simp [c₁, Function.update_of_ne hne2]
            rw [hc₁_ν₂, hrest]
            exact (hpair_mod.add_right _).symm
          have hne₁ : ¬ ((a : ℤ) ^ p - 1 ∣ ∑ ν ∈ U₁, c₁ ν * (a : ℤ) ^ exp ν) := by
            intro hdvd
            apply hne
            exact (hsum_mod.dvd_iff).mp hdvd
          have hU₁_ne : U₁.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro h0
            apply hne₁
            simp [h0]
          obtain ⟨U', hU'_ne, hU'_sub, c', hc', hcf', hU'_mod⟩ :=
            ih U₁.card (lt_of_lt_of_le hU₁_card hcard) (carryMergeStep a ℓ H) U₁ c₁ le_rfl
              (carryMergeHeight_pos hH 1) hc₁ hne₁
          refine ⟨U', hU'_ne, hU'_sub.trans hU₁_sub, c', fun ν hν => ⟨(hc' ν hν).1, ?_⟩, hcf',
            hU'_mod.trans hsum_mod⟩
          have hle1 : U₁.card - 1 + 1 ≤ U.card - 1 := by
            have := hU₁_ne.card_pos
            omega
          refine (hc' ν hν).2.trans ?_
          rw [carryMergeHeight_succ_eq_step]
          exact carryMergeHeight_mono (by omega) hle1
      rcases le_total (padicValInt ℓ (c μ₁)) (padicValInt ℓ (c μ₂)) with hle | hge
      · exact hmerge μ₁ hμ₁ μ₂ hμ₂ hμ_ne hle hcol
      · refine hmerge μ₂ hμ₂ μ₁ hμ₁ hμ_ne.symm hge ?_
        have hneg := congrArg Neg.neg hcol
        simpa using hneg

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
          (∑ ν ∈ U, c ν * (a : ℤ) ^ (exp ν)) [ZMOD ((a : ℤ) ^ p - 1)] :=
  exists_collision_free_carry_merge_aux ha hℓ hp exp U.card H U c le_rfl hH hc hne

private lemma cyclic_gcd_bound_of_shifted_unique_min
    {ι : Type*} [DecidableEq ι] {a ℓ p D H M_span : ℕ}
    (ha : 2 ≤ a) (hℓ : Nat.Prime ℓ) (ha_val : 1 ≤ padicValInt ℓ (a : ℤ))
    (hp : Nat.Prime p) (hD_pos : 1 ≤ D) (hD_lt : D < p) (_hH : 1 ≤ H)
    (U : Finset ι) (hU : U.Nonempty) (c : ι → ℤ) (exp : ι → ℕ) (m : ι → ℕ) (m0 : ℤ)
    (hc : ∀ ν ∈ U, c ν ≠ 0 ∧ (c ν).natAbs ≤ H)
    (hm : ∀ ν ∈ U, m ν ≤ M_span)
    (hcong : ∀ ν ∈ U, ((D : ℤ) * (exp ν : ℤ) : ZMod p) = ((m ν : ℤ) + m0 : ZMod p))
    (hinj : ∀ ν₁ ∈ U, ∀ ν₂ ∈ U, ν₁ ≠ ν₂ →
      D * padicValInt ℓ (c ν₁) + padicValInt ℓ (a : ℤ) * m ν₁ ≠
        D * padicValInt ℓ (c ν₂) + padicValInt ℓ (a : ℤ) * m ν₂) :
    Int.gcd (∑ ν ∈ U, c ν * (a : ℤ) ^ (exp ν)) ((a : ℤ) ^ p - 1) ≤
      (U.card * H) ^ D * a ^ M_span := by
  classical
  have : Fact (Nat.Prime ℓ) := ⟨hℓ⟩
  have : NeZero p := ⟨by omega⟩
  let Φ : ι → ℕ := fun ν => D * padicValInt ℓ (c ν) + padicValInt ℓ (a : ℤ) * m ν
  obtain ⟨νStar, hνStar_mem, hνStar_min⟩ := Finset.exists_min_image U Φ hU
  have hΦ_lt : ∀ ν ∈ U, ν ≠ νStar → Φ νStar < Φ ν := fun ν hν hne =>
    lt_of_le_of_ne (hνStar_min ν hν) (Ne.symm (hinj ν hν νStar hνStar_mem hne))
  let b : Fin D → ℤ := fun r => ∑ ν ∈ U with m ν % D = r.1, c ν * (a : ℤ) ^ (m ν / D)
  let rStar : Fin D := ⟨m νStar % D, Nat.mod_lt _ hD_pos⟩
  have ha0 : (a : ℤ) ≠ 0 := by omega
  have hterm_val : ∀ ν ∈ U,
      D * padicValInt ℓ (c ν * (a : ℤ) ^ (m ν / D)) + padicValInt ℓ (a : ℤ) * (m ν % D) = Φ ν := by
    intro ν hν
    have hcnz : c ν ≠ 0 := (hc ν hν).1
    have han_nz : (a : ℤ) ^ (m ν / D) ≠ 0 := pow_ne_zero _ ha0
    rw [padicValInt.mul hcnz han_nz, padicValInt_pow_eq _ ha0]
    have hdiv : D * (m ν / D) + m ν % D = m ν := Nat.div_add_mod (m ν) D
    simp only [Φ]
    calc
      D * (padicValInt ℓ (c ν) + (m ν / D) * padicValInt ℓ (a : ℤ)) +
          padicValInt ℓ (a : ℤ) * (m ν % D)
          = D * padicValInt ℓ (c ν) + padicValInt ℓ (a : ℤ) * (D * (m ν / D) + m ν % D) := by ring
      _ = D * padicValInt ℓ (c ν) + padicValInt ℓ (a : ℤ) * m ν := by rw [hdiv]
  have hbucket_star :
      b rStar ≠ 0 ∧ D * padicValInt ℓ (b rStar) + padicValInt ℓ (a : ℤ) * rStar.1 = Φ νStar := by
    let S := U.filter (fun ν => m ν % D = rStar.1)
    have hmem : νStar ∈ S := Finset.mem_filter.mpr ⟨hνStar_mem, rfl⟩
    let t : ι → ℤ := fun ν => c ν * (a : ℤ) ^ (m ν / D)
    have ht_star_nz : t νStar ≠ 0 := mul_ne_zero (hc νStar hνStar_mem).1 (pow_ne_zero _ ha0)
    set vStar : ℕ := padicValInt ℓ (t νStar)
    have hrest_dvd : (ℓ : ℤ) ^ (vStar + 1) ∣ ∑ ν ∈ S.erase νStar, t ν := by
      refine Finset.dvd_sum fun ν hν => ?_
      have hne : ν ≠ νStar := (Finset.mem_erase.mp hν).1
      have hνS := (Finset.mem_erase.mp hν).2
      have hνU : ν ∈ U := (Finset.mem_filter.mp hνS).1
      have hmod : m ν % D = rStar.1 := (Finset.mem_filter.mp hνS).2
      have hlt := hΦ_lt ν hνU hne
      rw [← hterm_val νStar hνStar_mem, ← hterm_val ν hνU, hmod] at hlt
      change D * vStar + padicValInt ℓ (a : ℤ) * rStar.1 <
        D * padicValInt ℓ (t ν) + padicValInt ℓ (a : ℤ) * rStar.1 at hlt
      have hv_lt : vStar < padicValInt ℓ (t ν) := by
        have : D * vStar < D * padicValInt ℓ (t ν) := by omega
        exact Nat.lt_of_mul_lt_mul_left this
      exact (padicValInt_dvd_iff (vStar + 1) (t ν)).mpr (Or.inr hv_lt)
    have hstar_ndvd : ¬ ((ℓ : ℤ) ^ (vStar + 1) ∣ t νStar) := by
      rw [padicValInt_dvd_iff]
      push Not
      exact ⟨ht_star_nz, Nat.lt_succ_self vStar⟩
    have hb_eq : b rStar = t νStar + ∑ ν ∈ S.erase νStar, t ν :=
      (Finset.add_sum_erase S t hmem).symm
    have hb_ndvd : ¬ ((ℓ : ℤ) ^ (vStar + 1) ∣ b rStar) := by
      intro hdvd
      apply hstar_ndvd
      rw [show t νStar = b rStar - ∑ ν ∈ S.erase νStar, t ν by linarith]
      exact dvd_sub hdvd hrest_dvd
    have hb_nz : b rStar ≠ 0 := by
      intro h0
      apply hb_ndvd
      rw [h0]
      exact dvd_zero _
    have hb_dvd : (ℓ : ℤ) ^ vStar ∣ b rStar := by
      rw [hb_eq]
      refine dvd_add (padicValInt_dvd (t νStar)) ?_
      exact dvd_trans (pow_dvd_pow (ℓ : ℤ) (Nat.le_succ vStar)) hrest_dvd
    have hval_ge : vStar ≤ padicValInt ℓ (b rStar) := by
      rw [padicValInt_dvd_iff] at hb_dvd
      exact hb_dvd.resolve_left hb_nz
    have hval_lt : padicValInt ℓ (b rStar) < vStar + 1 := by
      by_contra hge
      have : vStar + 1 ≤ padicValInt ℓ (b rStar) := Nat.le_of_not_lt hge
      exact hb_ndvd ((padicValInt_dvd_iff (vStar + 1) (b rStar)).mpr (Or.inr this))
    have hval_eq : padicValInt ℓ (b rStar) = vStar := by omega
    refine ⟨hb_nz, ?_⟩
    rw [hval_eq]
    exact hterm_val νStar hνStar_mem
  have hmin_bucket : ∀ r : Fin D, r ≠ rStar → b r ≠ 0 →
      D * padicValInt ℓ (b rStar) + padicValInt ℓ (a : ℤ) * rStar.1 <
        D * padicValInt ℓ (b r) + padicValInt ℓ (a : ℤ) * r.1 := by
    intro r hr_ne hb_nz
    let S := U.filter (fun ν => m ν % D = r.1)
    have hS_ne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      apply hb_nz
      simp [b, S, h0]
    let t : ι → ℕ := fun ν => padicValInt ℓ (c ν * (a : ℤ) ^ (m ν / D))
    obtain ⟨ν_m, hνm_mem, hνm_min⟩ := Finset.exists_min_image S t hS_ne
    have hνm_U : ν_m ∈ U := (Finset.mem_filter.mp hνm_mem).1
    have hνm_mod : m ν_m % D = r.1 := (Finset.mem_filter.mp hνm_mem).2
    have hνm_ne : ν_m ≠ νStar := by
      intro heq
      apply hr_ne
      ext
      rw [← hνm_mod, heq]
    have hdvd_br : (ℓ : ℤ) ^ (t ν_m) ∣ b r := by
      refine Finset.dvd_sum fun ν hν => ?_
      have hle : t ν_m ≤ t ν := hνm_min ν hν
      exact dvd_trans (pow_dvd_pow (ℓ : ℤ) hle) (padicValInt_dvd _)
    have hval_br : t ν_m ≤ padicValInt ℓ (b r) :=
      ((padicValInt_dvd_iff (t ν_m) (b r)).mp hdvd_br).resolve_left hb_nz
    have hΦ_strict := hΦ_lt ν_m hνm_U hνm_ne
    rw [← hterm_val ν_m hνm_U, hνm_mod, ← hbucket_star.2] at hΦ_strict
    have hmono : D * t ν_m + padicValInt ℓ (a : ℤ) * r.1 ≤
        D * padicValInt ℓ (b r) + padicValInt ℓ (a : ℤ) * r.1 := by
      nlinarith
    exact lt_of_lt_of_le hΦ_strict hmono
  have hdet_nz : (cyclicResultantMatrix (a : ℤ) D b).det ≠ 0 :=
    cyclicResultantMatrix_det_ne_zero_of_unique_padic_min b ha0 ha_val rStar
      hbucket_star.1 hmin_bucket
  -- Now prove gcd divides det(M_R)
  have hcop_Dp : Nat.Coprime D p :=
    ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hD_pos hD_lt)).symm
  let f : ℕ := ((D : ZMod p)⁻¹).val
  have hDf : D * f ≡ 1 [MOD p] := by
    have hD_unit : IsUnit (D : ZMod p) := (ZMod.isUnit_iff_coprime D p).mpr hcop_Dp
    have h1 : (D : ZMod p) * ((D : ZMod p)⁻¹) = 1 := ZMod.mul_inv_of_unit _ hD_unit
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    simpa [f] using h1
  let θ : ℤ := (a : ℤ) ^ f
  have hN_dvd : (a : ℤ) ^ p - 1 ∣ θ ^ D - (a : ℤ) := by
    rw [← Int.modEq_iff_dvd]
    have hmod_Df : ((f * D : ℕ) : ℤ) ≡ (1 : ℕ) [ZMOD p] := by
      rw [Int.natCast_modEq_iff, mul_comm]
      exact hDf
    have hpow := pow_modEq_pow_sub_one_of_modEq (a := a) hp.one_le hmod_Df
    simpa [θ, ← pow_mul] using hpow.symm
  let m0_mod : ℕ := (m0 % p).toNat
  have hm0_mod : (m0_mod : ℤ) = m0 % p :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hm0_ZMod : (m0_mod : ZMod p) = (m0 : ZMod p) := by
    rw [← ZMod.intCast_mod m0 p, ← hm0_mod]
    simp
  let g : ℕ := Int.gcd (∑ ν ∈ U, c ν * (a : ℤ) ^ (exp ν)) ((a : ℤ) ^ p - 1)
  have hgN : (g : ℤ) ∣ (a : ℤ) ^ p - 1 := Int.gcd_dvd_right _ _
  have hgF : (g : ℤ) ∣ ∑ ν ∈ U, c ν * (a : ℤ) ^ (exp ν) := Int.gcd_dvd_left _ _
  have hshift_mod : ((a : ℤ) ^ (f * m0_mod)) * (∑ r : Fin D, b r * θ ^ r.1) ≡
      ∑ ν ∈ U, c ν * (a : ℤ) ^ (exp ν) [ZMOD (a : ℤ) ^ p - 1] := by
    have hsum_b : ∑ r : Fin D, b r * θ ^ r.1 =
        ∑ ν ∈ U, c ν * ((a : ℤ) ^ (m ν / D) * θ ^ (m ν % D)) := by
      simp only [b, Finset.sum_mul]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun ν => (⟨m ν % D, Nat.mod_lt _ hD_pos⟩ : Fin D))
        (t := (Finset.univ : Finset (Fin D))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun r _ => ?_
      refine Finset.sum_congr (by ext ν; simp [Fin.ext_iff]) fun ν hν => ?_
      have hmod : m ν % D = r.1 := congrArg Fin.val (Finset.mem_filter.mp hν).2
      rw [hmod]
      ring
    rw [hsum_b, Finset.mul_sum, Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun ν hν => ?_
    rw [← Int.modEq_iff_dvd]
    have h1 : (a : ℤ) ^ (f * m0_mod) * (c ν * ((a : ℤ) ^ (m ν / D) * θ ^ (m ν % D))) =
        c ν * ((a : ℤ) ^ (f * m0_mod) * (a : ℤ) ^ (m ν / D) * (a : ℤ) ^ (f * (m ν % D))) := by
      simp only [θ, ← pow_mul]
      ring
    rw [h1]
    refine (Int.ModEq.refl (c ν)).mul ?_
    have hpow_a' : (a : ℤ) ^ (m ν / D) ≡ (a : ℤ) ^ (f * (D * (m ν / D))) [ZMOD (a : ℤ) ^ p - 1] := by
      have hsub : (a : ℤ) ^ (m ν / D) ≡ (θ ^ D) ^ (m ν / D) [ZMOD (a : ℤ) ^ p - 1] := by
        have hba : (a : ℤ) ≡ θ ^ D [ZMOD (a : ℤ) ^ p - 1] :=
          Int.modEq_iff_dvd.mpr hN_dvd
        exact hba.pow (m ν / D)
      simpa [θ, ← pow_mul, mul_comm, mul_assoc, mul_left_comm] using hsub
    have hcomb : (a : ℤ) ^ (f * m0_mod) * (a : ℤ) ^ (m ν / D) * (a : ℤ) ^ (f * (m ν % D)) ≡
        (a : ℤ) ^ (f * (m ν + m0_mod)) [ZMOD (a : ℤ) ^ p - 1] := by
      have hm_eq : f * m0_mod + f * (D * (m ν / D)) + f * (m ν % D) = f * (m ν + m0_mod) := by
        have hdiv := Nat.div_add_mod (m ν) D
        calc
          f * m0_mod + f * (D * (m ν / D)) + f * (m ν % D)
              = f * (m0_mod + (D * (m ν / D) + m ν % D)) := by ring
          _ = f * (m ν + m0_mod) := by rw [hdiv, add_comm]
      have hmul := ((Int.ModEq.refl ((a : ℤ) ^ (f * m0_mod))).mul hpow_a').mul
        (Int.ModEq.refl ((a : ℤ) ^ (f * (m ν % D))))
      conv_rhs at hmul => rw [← pow_add, ← pow_add, hm_eq]
      exact hmul
    refine hcomb.trans ?_
    refine pow_modEq_pow_sub_one_of_modEq hp.one_le ?_
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [hm0_ZMod]
    have hD_f : ((D : ZMod p) * (f : ZMod p)) = 1 := by
      have := hDf
      rw [← ZMod.natCast_eq_natCast_iff] at this
      simpa using this
    have hcong_ν : (D : ZMod p) * (exp ν : ZMod p) = (m ν : ZMod p) + (m0 : ZMod p) := by
      simpa using hcong ν hν
    calc
      (f : ZMod p) * ((m ν : ZMod p) + (m0 : ZMod p))
          = (f : ZMod p) * ((D : ZMod p) * (exp ν : ZMod p)) := by rw [← hcong_ν]
      _ = ((D : ZMod p) * (f : ZMod p)) * (exp ν : ZMod p) := by ring
      _ = (exp ν : ZMod p) := by rw [hD_f, one_mul]
  have hg_mul : (g : ℤ) ∣ (a : ℤ) ^ (f * m0_mod) * ∑ r : Fin D, b r * θ ^ r.1 :=
    ((hshift_mod.of_dvd hgN).dvd_iff).mpr hgF
  have hcop_ap : IsCoprime (a : ℤ) ((a : ℤ) ^ p - 1) := by
    refine ⟨(a : ℤ) ^ (p - 1), -1, ?_⟩
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
    calc
      (a : ℤ) ^ (p - 1) * (a : ℤ) + (-1) * ((a : ℤ) ^ p - 1)
          = (a : ℤ) ^ (p - 1 + 1) - (a : ℤ) ^ p + 1 := by rw [pow_succ]; ring
      _ = 1 := by rw [hp1]; ring
  have hcop_ag : IsCoprime ((a : ℤ) ^ (f * m0_mod)) (g : ℤ) :=
    (hcop_ap.pow_left).of_isCoprime_of_dvd_right hgN
  have hgB : (g : ℤ) ∣ ∑ r : Fin D, b r * θ ^ r.1 :=
    hcop_ag.symm.dvd_of_dvd_mul_left hg_mul
  have hg_det : (g : ℤ) ∣ (cyclicResultantMatrix (a : ℤ) D b).det :=
    cyclicResultantMatrix_dvd_det hD_pos b hN_dvd hgN hgB
  have hg_le_det : g ≤ (cyclicResultantMatrix (a : ℤ) D b).det.natAbs := by
    have hdvdN : g ∣ (cyclicResultantMatrix (a : ℤ) D b).det.natAbs :=
      Int.ofNat_dvd_left.mp hg_det
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hdet_nz) hdvdN
  exact hg_le_det.trans (cyclicResultantMatrix_det_natAbs_bound U m c (by omega) hD_pos hm
    (fun ν hν => (hc ν hν).2))

/-- **Theorem 2**: Subexponential GCD bound for any base `a ≥ 2` (without `v_ℓ(a) = 1`)
on a box-supported `p`-injective exponential sum with `ℓ`-coprime coefficients. -/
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
      (U.card * H) ^ (dirichletBound p d) * a ^ (dirichletBound p d * ∑ i : Fin d, (L i - 1)) := by
  classical
  have : Fact (Nat.Prime ℓ) := ⟨hℓ⟩
  have ha_val : 1 ≤ padicValInt ℓ (a : ℤ) := by
    by_contra h0
    have hz : padicValInt ℓ (a : ℤ) = 0 := Nat.eq_zero_of_not_pos h0
    rw [padicValInt.eq_zero_iff] at hz
    rcases hz with h1 | ha0 | hndvd
    · exact hℓ.ne_one h1
    · omega
    · exact hndvd (Int.ofNat_dvd.mpr hℓa)
  set B := dirichletBound p d
  have hB_spec := dirichletBound_spec hp.two_le hd
  obtain ⟨D, hD_pos, hD_le, E, hE_le, hE_cong⟩ :=
    exists_simultaneous_mod_approx hp.two_le hd (fun i => (u i : ℤ))
  have hD_lt : D < p := lt_of_le_of_lt hD_le hB_spec.2.2.2
  let e : (Fin d → ℕ) → ℤ := fun n => ∑ i : Fin d, (n i : ℤ) * E i
  let m0 : ℤ := U.inf' hU e
  let m : (Fin d → ℕ) → ℕ := fun n => (e n - m0).toNat
  have hm_eq : ∀ n ∈ U, (m n : ℤ) = e n - m0 := fun n hn =>
    Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.inf'_le e hn))
  let M_span := B * ∑ i : Fin d, (L i - 1)
  have hm_le : ∀ n ∈ U, m n ≤ M_span := by
    intro n hn
    obtain ⟨n₀, hn₀, hn₀_min⟩ := Finset.exists_mem_eq_inf' hU e
    have hdiff_le : e n - m0 ≤ (M_span : ℤ) := by
      change e n - U.inf' hU e ≤ (M_span : ℤ)
      rw [hn₀_min]
      calc
        e n - e n₀ = ∑ i : Fin d, ((n i : ℤ) - (n₀ i : ℤ)) * E i := by
          simp only [e, ← Finset.sum_sub_distrib, ← sub_mul]
        _ ≤ ∑ i : Fin d, ((L i - 1 : ℕ) : ℤ) * (B : ℤ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : n i ≤ L i - 1 := Nat.le_pred_of_lt (hBox n hn i)
          have h2 : n₀ i ≤ L i - 1 := Nat.le_pred_of_lt (hBox n₀ hn₀ i)
          have hEi : |E i| ≤ (B : ℤ) := by
            rw [Int.abs_eq_natAbs]
            exact_mod_cast hE_le i
          have hni : |(n i : ℤ) - (n₀ i : ℤ)| ≤ ((L i - 1 : ℕ) : ℤ) := by
            rw [abs_le]
            constructor <;> omega
          calc
            ((n i : ℤ) - (n₀ i : ℤ)) * E i ≤ |((n i : ℤ) - (n₀ i : ℤ)) * E i| := le_abs_self _
            _ = |(n i : ℤ) - (n₀ i : ℤ)| * |E i| := abs_mul _ _
            _ ≤ ((L i - 1 : ℕ) : ℤ) * (B : ℤ) :=
              mul_le_mul hni hEi (abs_nonneg _) (Nat.cast_nonneg _)
        _ = (M_span : ℤ) := by
          rw [← Finset.sum_mul]
          push_cast [M_span]
          ring
    zify
    rw [hm_eq n hn]
    exact hdiff_le
  have hcong : ∀ n ∈ U,
      ((D : ℤ) * ((∑ i : Fin d, n i * u i : ℕ) : ℤ) : ZMod p) = ((m n : ℤ) + m0 : ZMod p) := by
    intro n hn
    have hme := hm_eq n hn
    change ((D : ℤ) * ((∑ i : Fin d, n i * u i : ℕ) : ℤ) : ZMod p) = ((m n : ℤ) + m0 : ZMod p)
    rw [hme, Int.cast_sub, sub_add_cancel]
    simp only [e, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (D : ZMod p) * (u i : ZMod p) = (E i : ZMod p) := by
      have hdvd := hE_cong i
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd
      push_cast at hdvd ⊢
      linear_combination hdvd
    calc
      (D : ZMod p) * ((n i : ZMod p) * (u i : ZMod p))
          = (n i : ZMod p) * ((D : ZMod p) * (u i : ZMod p)) := by ring
      _ = (n i : ZMod p) * (E i : ZMod p) := by rw [hi]
  have hinj : ∀ n₁ ∈ U, ∀ n₂ ∈ U, n₁ ≠ n₂ →
      D * padicValInt ℓ (c n₁) + padicValInt ℓ (a : ℤ) * m n₁ ≠
        D * padicValInt ℓ (c n₂) + padicValInt ℓ (a : ℤ) * m n₂ := by
    intro n₁ hn₁ n₂ hn₂ hne hEq
    have hc1 : padicValInt ℓ (c n₁) = 0 :=
      padicValInt.eq_zero_iff.mpr (Or.inr (Or.inr (hc n₁ hn₁).2.1))
    have hc2 : padicValInt ℓ (c n₂) = 0 :=
      padicValInt.eq_zero_iff.mpr (Or.inr (Or.inr (hc n₂ hn₂).2.1))
    rw [hc1, hc2, mul_zero, zero_add, zero_add] at hEq
    have hm_eq12 : m n₁ = m n₂ := Nat.eq_of_mul_eq_mul_left ha_val hEq
    have hZ_eq : ((D : ℤ) * ((∑ i : Fin d, n₁ i * u i : ℕ) : ℤ) : ZMod p) =
        ((D : ℤ) * ((∑ i : Fin d, n₂ i * u i : ℕ) : ℤ) : ZMod p) := by
      rw [hcong n₁ hn₁, hcong n₂ hn₂, hm_eq12]
    have hcop_Dp : Nat.Coprime D p :=
      ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hD_pos hD_lt)).symm
    have hD_unit : IsUnit (D : ZMod p) := (ZMod.isUnit_iff_coprime D p).mpr hcop_Dp
    have hinv := congrArg (fun x => (D : ZMod p)⁻¹ * x) hZ_eq
    have hd1 : (D : ZMod p)⁻¹ * (D : ZMod p) = 1 := ZMod.inv_mul_of_unit _ hD_unit
    simp only [Int.cast_natCast] at hinv
    have hmod_eq : ((∑ i : Fin d, n₁ i * u i : ℕ) : ZMod p) =
        ((∑ i : Fin d, n₂ i * u i : ℕ) : ZMod p) := by
      linear_combination hinv - hd1 * ((∑ i : Fin d, n₁ i * u i : ℕ) : ZMod p) +
        hd1 * ((∑ i : Fin d, n₂ i * u i : ℕ) : ZMod p)
    exact hne (hInj n₁ hn₁ n₂ hn₂ hmod_eq)
  have hgcd_le := cyclic_gcd_bound_of_shifted_unique_min ha hℓ ha_val hp hD_pos hD_lt hH
    U hU c (fun n => ∑ i : Fin d, n i * u i) m m0 (fun n hn => ⟨(hc n hn).1, (hc n hn).2.2⟩)
    hm_le hcong hinj
  refine hgcd_le.trans ?_
  refine Nat.mul_le_mul_right _ ?_
  have hbase : 1 ≤ U.card * H := Nat.mul_pos hU.card_pos hH
  exact Nat.pow_le_pow_right hbase hD_le

/-- **Theorem 3**: Multivariate toric GCD bound allowing arbitrary `ℓ`-divisible
coefficients and resonance orbits, assuming `padicValInt ℓ a = 1` and nonvanishing mod `a^p - 1`. -/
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
        a ^ (dirichletBound p d * ∑ i : Fin d, K i) := by
  classical
  have : Fact (Nat.Prime ℓ) := ⟨hℓ⟩
  let exp : (Fin d → ℕ) → ℕ := fun ν => ∑ i : Fin d, ν i * u i
  obtain ⟨U', hU', hU'_sub, c', hc', hcf', hmod⟩ :=
    exists_collision_free_carry_merge ha hℓ hval hp hH U c exp hc hne
  have hgcd_eq :
      Int.gcd (∑ ν ∈ U, c ν * (a : ℤ) ^ exp ν) ((a : ℤ) ^ p - 1) =
        Int.gcd (∑ ν ∈ U', c' ν * (a : ℤ) ^ exp ν) ((a : ℤ) ^ p - 1) :=
    (int_gcd_eq_of_modEq hmod).symm
  rw [hgcd_eq]
  set B := dirichletBound p d
  have hB_spec := dirichletBound_spec hp.two_le hd
  obtain ⟨D, hD_pos, hD_le, E, hE_le, hE_cong⟩ :=
    exists_simultaneous_mod_approx hp.two_le hd (fun i => (u i : ℤ))
  have hD_lt : D < p := lt_of_le_of_lt hD_le hB_spec.2.2.2
  let e : (Fin d → ℕ) → ℤ := fun ν => ∑ i : Fin d, (ν i : ℤ) * E i
  let m0 : ℤ := U'.inf' hU' e
  let m : (Fin d → ℕ) → ℕ := fun ν => (e ν - m0).toNat
  have hm_eq : ∀ ν ∈ U', (m ν : ℤ) = e ν - m0 := fun ν hν =>
    Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.inf'_le e hν))
  let M_span := B * ∑ i : Fin d, K i
  have hm_le : ∀ ν ∈ U', m ν ≤ M_span := by
    intro ν hν
    obtain ⟨ν₀, hν₀, hν₀_min⟩ := Finset.exists_mem_eq_inf' hU' e
    have hdiff_le : e ν - m0 ≤ (M_span : ℤ) := by
      change e ν - U'.inf' hU' e ≤ (M_span : ℤ)
      rw [hν₀_min]
      calc
        e ν - e ν₀ = ∑ i : Fin d, ((ν i : ℤ) - (ν₀ i : ℤ)) * E i := by
          simp only [e, ← Finset.sum_sub_distrib, ← sub_mul]
        _ ≤ ∑ i : Fin d, (K i : ℤ) * (B : ℤ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : ν i ≤ K i := hDeg ν (hU'_sub hν) i
          have h2 : ν₀ i ≤ K i := hDeg ν₀ (hU'_sub hν₀) i
          have hEi : |E i| ≤ (B : ℤ) := by
            rw [Int.abs_eq_natAbs]
            exact_mod_cast hE_le i
          have hni : |(ν i : ℤ) - (ν₀ i : ℤ)| ≤ (K i : ℤ) := by
            rw [abs_le]
            constructor <;> omega
          calc
            ((ν i : ℤ) - (ν₀ i : ℤ)) * E i ≤ |((ν i : ℤ) - (ν₀ i : ℤ)) * E i| := le_abs_self _
            _ = |(ν i : ℤ) - (ν₀ i : ℤ)| * |E i| := abs_mul _ _
            _ ≤ (K i : ℤ) * (B : ℤ) :=
              mul_le_mul hni hEi (abs_nonneg _) (Nat.cast_nonneg _)
        _ = (M_span : ℤ) := by
          rw [← Finset.sum_mul]
          push_cast [M_span]
          ring
    zify
    rw [hm_eq ν hν]
    exact hdiff_le
  have hcong : ∀ ν ∈ U',
      ((D : ℤ) * (exp ν : ℤ) : ZMod p) = ((m ν : ℤ) + m0 : ZMod p) := by
    intro ν hν
    have hme := hm_eq ν hν
    change ((D : ℤ) * (exp ν : ℤ) : ZMod p) = ((m ν : ℤ) + m0 : ZMod p)
    rw [hme, Int.cast_sub, sub_add_cancel]
    simp only [e, exp, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (D : ZMod p) * (u i : ZMod p) = (E i : ZMod p) := by
      have hdvd := hE_cong i
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd
      push_cast at hdvd ⊢
      linear_combination hdvd
    calc
      (D : ZMod p) * ((ν i : ZMod p) * (u i : ZMod p))
          = (ν i : ZMod p) * ((D : ZMod p) * (u i : ZMod p)) := by ring
      _ = (ν i : ZMod p) * (E i : ZMod p) := by rw [hi]
  have hinj : ∀ ν₁ ∈ U', ∀ ν₂ ∈ U', ν₁ ≠ ν₂ →
      D * padicValInt ℓ (c' ν₁) + padicValInt ℓ (a : ℤ) * m ν₁ ≠
        D * padicValInt ℓ (c' ν₂) + padicValInt ℓ (a : ℤ) * m ν₂ := by
    intro ν₁ hν₁ ν₂ hν₂ hne12 hEq
    rw [hval, one_mul, one_mul] at hEq
    have hZ : ((D : ℤ) * ((exp ν₁ : ℤ) - (exp ν₂ : ℤ)) : ZMod p) =
        ((D : ℤ) * ((padicValInt ℓ (c' ν₂) : ℤ) - (padicValInt ℓ (c' ν₁) : ℤ)) : ZMod p) := by
      have hm1 : (D : ZMod p) * (exp ν₁ : ZMod p) = (m ν₁ : ZMod p) + (m0 : ZMod p) := by
        simpa using hcong ν₁ hν₁
      have hm2 : (D : ZMod p) * (exp ν₂ : ZMod p) = (m ν₂ : ZMod p) + (m0 : ZMod p) := by
        simpa using hcong ν₂ hν₂
      have hEqZ : (D : ZMod p) * (padicValInt ℓ (c' ν₁) : ZMod p) + (m ν₁ : ZMod p) =
          (D : ZMod p) * (padicValInt ℓ (c' ν₂) : ZMod p) + (m ν₂ : ZMod p) := by
        have hEqNat : ((D * padicValInt ℓ (c' ν₁) + m ν₁ : ℕ) : ZMod p) =
            ((D * padicValInt ℓ (c' ν₂) + m ν₂ : ℕ) : ZMod p) := congrArg Nat.cast hEq
        simpa using hEqNat
      push_cast
      linear_combination hm1 - hm2 + hEqZ
    have hcop_Dp : Nat.Coprime D p :=
      ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hD_pos hD_lt)).symm
    have hD_unit : IsUnit (D : ZMod p) := (ZMod.isUnit_iff_coprime D p).mpr hcop_Dp
    have hinv := congrArg (fun x => (D : ZMod p)⁻¹ * x) hZ
    have hd1 : (D : ZMod p)⁻¹ * (D : ZMod p) = 1 := ZMod.inv_mul_of_unit _ hD_unit
    have hcol : ((exp ν₁ : ℤ) - (exp ν₂ : ℤ) : ZMod p) =
        ((padicValInt ℓ (c' ν₂) : ℤ) - (padicValInt ℓ (c' ν₁) : ℤ) : ZMod p) := by
      push_cast at hinv ⊢
      linear_combination hinv - hd1 * ((exp ν₁ : ZMod p) - (exp ν₂ : ZMod p)) +
        hd1 * ((padicValInt ℓ (c' ν₂) : ZMod p) - (padicValInt ℓ (c' ν₁) : ZMod p))
    exact hcf' ν₁ hν₁ ν₂ hν₂ hne12 hcol
  set H' := carryMergeHeight a ℓ H (U.card - 1)
  have hH' : 1 ≤ H' := carryMergeHeight_pos hH _
  have hgcd_le := cyclic_gcd_bound_of_shifted_unique_min ha hℓ (by omega) hp hD_pos hD_lt hH'
    U' hU' c' exp m m0 hc' hm_le hcong hinj
  refine hgcd_le.trans ?_
  refine Nat.mul_le_mul_right _ ?_
  have hcard_le : U'.card ≤ U.card := Finset.card_le_card hU'_sub
  have hbase : 1 ≤ U'.card * H' := Nat.mul_pos hU'.card_pos hH'
  calc
    (U'.card * H') ^ D ≤ (U'.card * H') ^ B := Nat.pow_le_pow_right hbase hD_le
    _ ≤ (U.card * H') ^ B := Nat.pow_le_pow_left (Nat.mul_le_mul_right H' hcard_le) B

/-- **Theorem 1(1)**: Moving `w`-term exponential polynomial GCD bound for arbitrary `a ≥ 2`
with `ℓ`-coprime coefficients. -/
theorem moving_exp_poly_gcd_bound_coprime
    {a ℓ p w H : ℕ} (ha : 2 ≤ a) (hℓ : Nat.Prime ℓ) (hℓa : ℓ ∣ a)
    (hp : Nat.Prime p) (hw : 2 ≤ w) (hH : 1 ≤ H)
    (u : Fin w → ℕ) (hu_mono : StrictMono u) (hu_lt : ∀ j : Fin w, u j < p)
    (c : Fin w → ℤ)
    (hc : ∀ j : Fin w, c j ≠ 0 ∧ ¬ ((ℓ : ℤ) ∣ c j) ∧ (c j).natAbs ≤ H) :
    Int.gcd (∑ j : Fin w, c j * (a : ℤ) ^ (u j)) ((a : ℤ) ^ p - 1) ≤
      (w * H) ^ (dirichletBound p (w - 1)) * a ^ (2 * dirichletBound p (w - 1)) := by
  classical
  have : Fact (Nat.Prime ℓ) := ⟨hℓ⟩
  have ha_val : 1 ≤ padicValInt ℓ (a : ℤ) := by
    by_contra h0
    have hz : padicValInt ℓ (a : ℤ) = 0 := Nat.eq_zero_of_not_pos h0
    rw [padicValInt.eq_zero_iff] at hz
    rcases hz with h1 | ha0 | hndvd
    · exact hℓ.ne_one h1
    · omega
    · exact hndvd (Int.ofNat_dvd.mpr hℓa)
  set d := w - 1
  have hd : 1 ≤ d := by omega
  set B := dirichletBound p d
  have hB_spec := dirichletBound_spec hp.two_le hd
  let j0 : Fin w := ⟨0, by omega⟩
  let exp : Fin w → ℕ := fun j => u j - u j0
  let u_diff : Fin d → ℕ := fun i => u ⟨i.1 + 1, by omega⟩ - u j0
  obtain ⟨D, hD_pos, hD_le, E, hE_le, hE_cong⟩ :=
    exists_simultaneous_mod_approx hp.two_le hd (fun i => (u_diff i : ℤ))
  have hD_lt : D < p := lt_of_le_of_lt hD_le hB_spec.2.2.2
  let e : Fin w → ℤ := fun j => if h : j.1 = 0 then 0 else E ⟨j.1 - 1, by omega⟩
  have hU_ne : (Finset.univ : Finset (Fin w)).Nonempty := ⟨j0, Finset.mem_univ j0⟩
  let m0 : ℤ := (Finset.univ : Finset (Fin w)).inf' hU_ne e
  let m : Fin w → ℕ := fun j => (e j - m0).toNat
  have hm_eq : ∀ j : Fin w, (m j : ℤ) = e j - m0 := fun j =>
    Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.inf'_le e (Finset.mem_univ j)))
  have hm_le : ∀ j ∈ (Finset.univ : Finset (Fin w)), m j ≤ 2 * B := by
    intro j _
    obtain ⟨j_min, _, hj_min⟩ := Finset.exists_mem_eq_inf' hU_ne e
    have he_abs : ∀ k : Fin w, |e k| ≤ (B : ℤ) := fun k => by
      simp only [e]
      split_ifs
      · simp
      · rw [Int.abs_eq_natAbs]
        exact_mod_cast hE_le _
    have hdiff : e j - m0 ≤ (2 * B : ℤ) := by
      change e j - (Finset.univ : Finset (Fin w)).inf' hU_ne e ≤ (2 * B : ℤ)
      rw [hj_min]
      have h1 := (le_abs_self (e j)).trans (he_abs j)
      have h2 := (neg_le_abs (e j_min)).trans (he_abs j_min)
      linarith
    zify
    rw [hm_eq j]
    exact hdiff
  have hcong : ∀ j ∈ (Finset.univ : Finset (Fin w)),
      ((D : ℤ) * (exp j : ℤ) : ZMod p) = ((m j : ℤ) + m0 : ZMod p) := by
    intro j _
    have hme := hm_eq j
    change ((D : ℤ) * (exp j : ℤ) : ZMod p) = ((m j : ℤ) + m0 : ZMod p)
    rw [hme, Int.cast_sub, sub_add_cancel]
    simp only [e]
    split_ifs with hj0
    · have hj_eq : j = j0 := Fin.ext hj0
      simp [exp, hj_eq]
    · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero hj0
      have hexp_eq : exp j = u_diff ⟨j.1 - 1, by omega⟩ := by
        simp only [exp, u_diff]
        congr 2
        ext
        dsimp only
        omega
      rw [hexp_eq]
      have hdvd := hE_cong ⟨j.1 - 1, by omega⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd
      push_cast at hdvd ⊢
      linear_combination hdvd
  have hinj : ∀ j₁ ∈ (Finset.univ : Finset (Fin w)), ∀ j₂ ∈ (Finset.univ : Finset (Fin w)),
      j₁ ≠ j₂ →
      D * padicValInt ℓ (c j₁) + padicValInt ℓ (a : ℤ) * m j₁ ≠
        D * padicValInt ℓ (c j₂) + padicValInt ℓ (a : ℤ) * m j₂ := by
    intro j₁ _ j₂ _ hne hEq
    have hc1 : padicValInt ℓ (c j₁) = 0 :=
      padicValInt.eq_zero_iff.mpr (Or.inr (Or.inr (hc j₁).2.1))
    have hc2 : padicValInt ℓ (c j₂) = 0 :=
      padicValInt.eq_zero_iff.mpr (Or.inr (Or.inr (hc j₂).2.1))
    rw [hc1, hc2, mul_zero, zero_add, zero_add] at hEq
    have hm_eq12 : m j₁ = m j₂ := Nat.eq_of_mul_eq_mul_left ha_val hEq
    have hZ_eq : ((D : ℤ) * (exp j₁ : ℤ) : ZMod p) = ((D : ℤ) * (exp j₂ : ℤ) : ZMod p) := by
      rw [hcong j₁ (Finset.mem_univ j₁), hcong j₂ (Finset.mem_univ j₂), hm_eq12]
    have hcop_Dp : Nat.Coprime D p :=
      ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hD_pos hD_lt)).symm
    have hD_unit : IsUnit (D : ZMod p) := (ZMod.isUnit_iff_coprime D p).mpr hcop_Dp
    have hinv := congrArg (fun x => (D : ZMod p)⁻¹ * x) hZ_eq
    have hd1 : (D : ZMod p)⁻¹ * (D : ZMod p) = 1 := ZMod.inv_mul_of_unit _ hD_unit
    have hexp_ZMod : ((exp j₁ : ℕ) : ZMod p) = ((exp j₂ : ℕ) : ZMod p) := by
      push_cast at hinv ⊢
      linear_combination hinv - hd1 * ((exp j₁ : ℕ) : ZMod p) + hd1 * ((exp j₂ : ℕ) : ZMod p)
    have hexp1_lt : exp j₁ < p := lt_of_le_of_lt (Nat.sub_le _ _) (hu_lt j₁)
    have hexp2_lt : exp j₂ < p := lt_of_le_of_lt (Nat.sub_le _ _) (hu_lt j₂)
    have hv := congrArg ZMod.val hexp_ZMod
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hexp1_lt,
      Nat.mod_eq_of_lt hexp2_lt] at hv
    have hu_eq : u j₁ = u j₂ := by
      have hj0_le1 : u j0 ≤ u j₁ := hu_mono.monotone (Nat.zero_le _)
      have hj0_le2 : u j0 ≤ u j₂ := hu_mono.monotone (Nat.zero_le _)
      dsimp only [exp] at hv
      omega
    exact hne (hu_mono.injective hu_eq)
  have hsum_factor : ∑ j : Fin w, c j * (a : ℤ) ^ (u j) =
      (a : ℤ) ^ (u j0) * ∑ j : Fin w, c j * (a : ℤ) ^ (exp j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj0_le : u j0 ≤ u j := hu_mono.monotone (Nat.zero_le _)
    have hpow : (a : ℤ) ^ u j0 * (a : ℤ) ^ exp j = (a : ℤ) ^ u j := by
      rw [← pow_add, Nat.add_sub_of_le hj0_le]
    calc
      c j * (a : ℤ) ^ u j = c j * ((a : ℤ) ^ u j0 * (a : ℤ) ^ exp j) := by rw [hpow]
      _ = (a : ℤ) ^ u j0 * (c j * (a : ℤ) ^ exp j) := by ring
  have hcop_ap : IsCoprime ((a : ℤ) ^ u j0) ((a : ℤ) ^ p - 1) := by
    refine IsCoprime.pow_left ⟨(a : ℤ) ^ (p - 1), -1, ?_⟩
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
    calc
      (a : ℤ) ^ (p - 1) * (a : ℤ) + (-1) * ((a : ℤ) ^ p - 1)
          = (a : ℤ) ^ (p - 1 + 1) - (a : ℤ) ^ p + 1 := by rw [pow_succ]; ring
      _ = 1 := by rw [hp1]; ring
  have hgcd_eq :
      Int.gcd (∑ j : Fin w, c j * (a : ℤ) ^ (u j)) ((a : ℤ) ^ p - 1) =
        Int.gcd (∑ j : Fin w, c j * (a : ℤ) ^ (exp j)) ((a : ℤ) ^ p - 1) := by
    rw [hsum_factor]
    exact int_gcd_mul_left_of_coprime hcop_ap
  rw [hgcd_eq]
  have hbound := cyclic_gcd_bound_of_shifted_unique_min ha hℓ ha_val hp hD_pos hD_lt hH
    Finset.univ hU_ne c exp m m0 (fun j _ => ⟨(hc j).1, (hc j).2.2⟩) hm_le hcong hinj
  refine hbound.trans ?_
  simp only [Finset.card_univ, Fintype.card_fin]
  refine Nat.mul_le_mul_right _ ?_
  exact Nat.pow_le_pow_right (Nat.mul_pos (by omega) hH) hD_le

/-- **Theorem 1(2)**: Moving `w`-term exponential polynomial GCD bound for general coefficients
(allowing `ℓ ∣ c j`) when `padicValInt ℓ a = 1` and the sum does not vanish modulo `a^p - 1`. -/
theorem moving_exp_poly_gcd_bound_general
    {a ℓ p w H : ℕ} (ha : 2 ≤ a) (hℓ : Nat.Prime ℓ) (hval : padicValInt ℓ (a : ℤ) = 1)
    (hp : Nat.Prime p) (hw : 2 ≤ w) (hH : 1 ≤ H)
    (u : Fin w → ℕ) (hu_mono : StrictMono u) (_hu_lt : ∀ j : Fin w, u j < p)
    (c : Fin w → ℤ) (hc : ∀ j : Fin w, c j ≠ 0 ∧ (c j).natAbs ≤ H)
    (hne : ¬ ((a : ℤ) ^ p - 1 ∣ ∑ j : Fin w, c j * (a : ℤ) ^ (u j))) :
    Int.gcd (∑ j : Fin w, c j * (a : ℤ) ^ (u j)) ((a : ℤ) ^ p - 1) ≤
      (w * carryMergeHeight a ℓ H (w - 1)) ^ (dirichletBound p (w - 1)) *
        a ^ (2 * dirichletBound p (w - 1)) := by
  classical
  have : Fact (Nat.Prime ℓ) := ⟨hℓ⟩
  set d := w - 1
  have hd : 1 ≤ d := by omega
  set B := dirichletBound p d
  have hB_spec := dirichletBound_spec hp.two_le hd
  let j0 : Fin w := ⟨0, by omega⟩
  let exp : Fin w → ℕ := fun j => u j - u j0
  let u_diff : Fin d → ℕ := fun i => u ⟨i.1 + 1, by omega⟩ - u j0
  have hsum_factor : ∑ j : Fin w, c j * (a : ℤ) ^ (u j) =
      (a : ℤ) ^ (u j0) * ∑ j : Fin w, c j * (a : ℤ) ^ (exp j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj0_le : u j0 ≤ u j := hu_mono.monotone (Nat.zero_le _)
    have hpow : (a : ℤ) ^ u j0 * (a : ℤ) ^ exp j = (a : ℤ) ^ u j := by
      rw [← pow_add, Nat.add_sub_of_le hj0_le]
    calc
      c j * (a : ℤ) ^ u j = c j * ((a : ℤ) ^ u j0 * (a : ℤ) ^ exp j) := by rw [hpow]
      _ = (a : ℤ) ^ u j0 * (c j * (a : ℤ) ^ exp j) := by ring
  have hcop_ap : IsCoprime ((a : ℤ) ^ u j0) ((a : ℤ) ^ p - 1) := by
    refine IsCoprime.pow_left ⟨(a : ℤ) ^ (p - 1), -1, ?_⟩
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
    calc
      (a : ℤ) ^ (p - 1) * (a : ℤ) + (-1) * ((a : ℤ) ^ p - 1)
          = (a : ℤ) ^ (p - 1 + 1) - (a : ℤ) ^ p + 1 := by rw [pow_succ]; ring
      _ = 1 := by rw [hp1]; ring
  have hne_exp : ¬ ((a : ℤ) ^ p - 1 ∣ ∑ j : Fin w, c j * (a : ℤ) ^ (exp j)) := by
    intro hdvd
    apply hne
    rw [hsum_factor]
    exact dvd_mul_of_dvd_right hdvd _
  have hgcd_factor :
      Int.gcd (∑ j : Fin w, c j * (a : ℤ) ^ (u j)) ((a : ℤ) ^ p - 1) =
        Int.gcd (∑ j : Fin w, c j * (a : ℤ) ^ (exp j)) ((a : ℤ) ^ p - 1) := by
    rw [hsum_factor]
    exact int_gcd_mul_left_of_coprime hcop_ap
  rw [hgcd_factor]
  obtain ⟨U', hU', hU'_sub, c', hc', hcf', hmod⟩ :=
    exists_collision_free_carry_merge ha hℓ hval hp hH Finset.univ c exp (fun j _ => hc j) hne_exp
  have hgcd_eq :
      Int.gcd (∑ j : Fin w, c j * (a : ℤ) ^ exp j) ((a : ℤ) ^ p - 1) =
        Int.gcd (∑ j ∈ U', c' j * (a : ℤ) ^ exp j) ((a : ℤ) ^ p - 1) :=
    (int_gcd_eq_of_modEq hmod).symm
  rw [hgcd_eq]
  obtain ⟨D, hD_pos, hD_le, E, hE_le, hE_cong⟩ :=
    exists_simultaneous_mod_approx hp.two_le hd (fun i => (u_diff i : ℤ))
  have hD_lt : D < p := lt_of_le_of_lt hD_le hB_spec.2.2.2
  let e : Fin w → ℤ := fun j => if h : j.1 = 0 then 0 else E ⟨j.1 - 1, by omega⟩
  let m0 : ℤ := U'.inf' hU' e
  let m : Fin w → ℕ := fun j => (e j - m0).toNat
  have hm_eq : ∀ j ∈ U', (m j : ℤ) = e j - m0 := fun j hj =>
    Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.inf'_le e hj))
  have hm_le : ∀ j ∈ U', m j ≤ 2 * B := by
    intro j hj
    obtain ⟨j_min, _, hj_min⟩ := Finset.exists_mem_eq_inf' hU' e
    have he_abs : ∀ k : Fin w, |e k| ≤ (B : ℤ) := fun k => by
      simp only [e]
      split_ifs
      · simp
      · rw [Int.abs_eq_natAbs]
        exact_mod_cast hE_le _
    have hdiff : e j - m0 ≤ (2 * B : ℤ) := by
      change e j - U'.inf' hU' e ≤ (2 * B : ℤ)
      rw [hj_min]
      have h1 := (le_abs_self (e j)).trans (he_abs j)
      have h2 := (neg_le_abs (e j_min)).trans (he_abs j_min)
      linarith
    zify
    rw [hm_eq j hj]
    exact hdiff
  have hcong : ∀ j ∈ U',
      ((D : ℤ) * (exp j : ℤ) : ZMod p) = ((m j : ℤ) + m0 : ZMod p) := by
    intro j hj
    have hme := hm_eq j hj
    change ((D : ℤ) * (exp j : ℤ) : ZMod p) = ((m j : ℤ) + m0 : ZMod p)
    rw [hme, Int.cast_sub, sub_add_cancel]
    simp only [e]
    split_ifs with hj0
    · have hj_eq : j = j0 := Fin.ext hj0
      simp [exp, hj_eq]
    · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero hj0
      have hexp_eq : exp j = u_diff ⟨j.1 - 1, by omega⟩ := by
        simp only [exp, u_diff]
        congr 2
        ext
        dsimp only
        omega
      rw [hexp_eq]
      have hdvd := hE_cong ⟨j.1 - 1, by omega⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd
      push_cast at hdvd ⊢
      linear_combination hdvd
  have hinj : ∀ j₁ ∈ U', ∀ j₂ ∈ U', j₁ ≠ j₂ →
      D * padicValInt ℓ (c' j₁) + padicValInt ℓ (a : ℤ) * m j₁ ≠
        D * padicValInt ℓ (c' j₂) + padicValInt ℓ (a : ℤ) * m j₂ := by
    intro j₁ hj₁ j₂ hj₂ hne12 hEq
    rw [hval, one_mul, one_mul] at hEq
    have hZ : ((D : ℤ) * ((exp j₁ : ℤ) - (exp j₂ : ℤ)) : ZMod p) =
        ((D : ℤ) * ((padicValInt ℓ (c' j₂) : ℤ) - (padicValInt ℓ (c' j₁) : ℤ)) : ZMod p) := by
      have hm1 : (D : ZMod p) * (exp j₁ : ZMod p) = (m j₁ : ZMod p) + (m0 : ZMod p) := by
        simpa using hcong j₁ hj₁
      have hm2 : (D : ZMod p) * (exp j₂ : ZMod p) = (m j₂ : ZMod p) + (m0 : ZMod p) := by
        simpa using hcong j₂ hj₂
      have hEqZ : (D : ZMod p) * (padicValInt ℓ (c' j₁) : ZMod p) + (m j₁ : ZMod p) =
          (D : ZMod p) * (padicValInt ℓ (c' j₂) : ZMod p) + (m j₂ : ZMod p) := by
        have hEqNat : ((D * padicValInt ℓ (c' j₁) + m j₁ : ℕ) : ZMod p) =
            ((D * padicValInt ℓ (c' j₂) + m j₂ : ℕ) : ZMod p) := congrArg Nat.cast hEq
        simpa using hEqNat
      push_cast
      linear_combination hm1 - hm2 + hEqZ
    have hcop_Dp : Nat.Coprime D p :=
      ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hD_pos hD_lt)).symm
    have hD_unit : IsUnit (D : ZMod p) := (ZMod.isUnit_iff_coprime D p).mpr hcop_Dp
    have hinv := congrArg (fun x => (D : ZMod p)⁻¹ * x) hZ
    have hd1 : (D : ZMod p)⁻¹ * (D : ZMod p) = 1 := ZMod.inv_mul_of_unit _ hD_unit
    have hcol : ((exp j₁ : ℤ) - (exp j₂ : ℤ) : ZMod p) =
        ((padicValInt ℓ (c' j₂) : ℤ) - (padicValInt ℓ (c' j₁) : ℤ) : ZMod p) := by
      push_cast at hinv ⊢
      linear_combination hinv - hd1 * ((exp j₁ : ZMod p) - (exp j₂ : ZMod p)) +
        hd1 * ((padicValInt ℓ (c' j₂) : ZMod p) - (padicValInt ℓ (c' j₁) : ZMod p))
    exact hcf' j₁ hj₁ j₂ hj₂ hne12 hcol
  simp only [Finset.card_univ, Fintype.card_fin] at hc'
  set H' := carryMergeHeight a ℓ H (w - 1)
  have hH' : 1 ≤ H' := carryMergeHeight_pos hH _
  have hbound := cyclic_gcd_bound_of_shifted_unique_min ha hℓ (by omega) hp hD_pos hD_lt hH'
    U' hU' c' exp m m0 hc' hm_le hcong hinj
  refine hbound.trans ?_
  refine Nat.mul_le_mul_right _ ?_
  have hcard_le : U'.card ≤ w := by
    have := Finset.card_le_card hU'_sub
    simpa using this
  have hbase : 1 ≤ U'.card * H' := Nat.mul_pos hU'.card_pos hH'
  calc
    (U'.card * H') ^ D ≤ (U'.card * H') ^ B := Nat.pow_le_pow_right hbase hD_le
    _ ≤ (w * H') ^ B := Nat.pow_le_pow_left (Nat.mul_le_mul_right H' hcard_le) B

/-! ## Layer 4: Sharpness Counterexamples and Quadratic Lucas Bifurcation (Theorem 1(4) & Theorem 4) -/

/-- **Theorem 1(4a)**: For a perfect power base `a = b^e` (`b ≥ 2, e ≥ 2`) and prime `p ∤ e`,
there exists `1 ≤ u₁ < p` with `b * a^{u₁} - 1 ≢ 0 (mod a^p - 1)` and `b^p - 1 ≤ gcd(b a^{u₁} - 1, a^p - 1)`. -/
theorem perfect_power_base_binomial_exponential_gcd
    {b e p : ℕ} (hb : 2 ≤ b) (he : 2 ≤ e) (hp : Nat.Prime p) (hp_ndvd : ¬ p ∣ e) :
    ∃ u₁ : ℕ, 1 ≤ u₁ ∧ u₁ < p ∧
      ¬ ((b ^ e : ℤ) ^ p - 1 ∣ (b : ℤ) * (b ^ e : ℤ) ^ u₁ - 1) ∧
      b ^ p - 1 ≤ Int.gcd ((b : ℤ) * (b ^ e : ℤ) ^ u₁ - 1) ((b ^ e : ℤ) ^ p - 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have he_cop : Nat.Coprime e p := (hp.coprime_iff_not_dvd.mpr hp_ndvd).symm
  have he_unit : IsUnit (e : ZMod p) := (ZMod.isUnit_iff_coprime e p).mpr he_cop
  let u₁ : ℕ := ((-1 : ZMod p) * (e : ZMod p)⁻¹).val
  have hu₁_lt : u₁ < p := ZMod.val_lt _
  have hu₁_mod : ((e * u₁ + 1 : ℕ) : ZMod p) = 0 := by
    have hval : (u₁ : ZMod p) = (-1 : ZMod p) * (e : ZMod p)⁻¹ := ZMod.natCast_zmod_val _
    push_cast
    rw [hval]
    calc
      (e : ZMod p) * ((-1 : ZMod p) * (e : ZMod p)⁻¹) + 1
          = -((e : ZMod p) * (e : ZMod p)⁻¹) + 1 := by ring
      _ = -1 + 1 := by rw [ZMod.mul_inv_of_unit _ he_unit]
      _ = 0 := by ring
  have hu₁_pos : 1 ≤ u₁ := by
    by_contra h0
    have hz : u₁ = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, mul_zero, zero_add] at hu₁_mod
    have hp1 : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp hu₁_mod
    exact hp.not_dvd_one hp1
  have hp_dvd_exp : p ∣ e * u₁ + 1 := (ZMod.natCast_eq_zero_iff _ p).mp hu₁_mod
  obtain ⟨k, hk⟩ := hp_dvd_exp
  have hdvd_left : (b : ℤ) ^ p - 1 ∣ (b : ℤ) * (b ^ e : ℤ) ^ u₁ - 1 := by
    have hpow_eq : (b : ℤ) * (b ^ e : ℤ) ^ u₁ - 1 = ((b : ℤ) ^ p) ^ k - 1 := by
      rw [← pow_mul, ← pow_succ', ← pow_mul, hk]
    rw [hpow_eq]
    simpa using sub_one_dvd_pow_sub_one ((b : ℤ) ^ p) k
  have hdvd_right : (b : ℤ) ^ p - 1 ∣ (b ^ e : ℤ) ^ p - 1 := by
    have hpow_eq : (b ^ e : ℤ) ^ p - 1 = ((b : ℤ) ^ p) ^ e - 1 := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [hpow_eq]
    simpa using sub_one_dvd_pow_sub_one ((b : ℤ) ^ p) e
  have hgcd_dvd : (b : ℤ) ^ p - 1 ∣
      (Int.gcd ((b : ℤ) * (b ^ e : ℤ) ^ u₁ - 1) ((b ^ e : ℤ) ^ p - 1) : ℤ) :=
    Int.dvd_coe_gcd hdvd_left hdvd_right
  have hgcd_pos : 0 < Int.gcd ((b : ℤ) * (b ^ e : ℤ) ^ u₁ - 1) ((b ^ e : ℤ) ^ p - 1) := by
    rw [Int.gcd_pos_iff]
    right
    have h2e : 2 ≤ 2 ^ e := Nat.le_self_pow (by omega) 2
    have hbe_ge : (2 : ℤ) ≤ (b ^ e : ℤ) := by
      exact_mod_cast h2e.trans (Nat.pow_le_pow_left hb e)
    have hp_pos : 1 ≤ p := hp.one_lt.le
    have hpow2 : (2 : ℤ) ≤ (b ^ e : ℤ) ^ p := by
      have h1 : (b ^ e : ℤ) ^ 1 ≤ (b ^ e : ℤ) ^ p := pow_le_pow_right₀ (by omega) hp_pos
      exact hbe_ge.trans (by simpa using h1)
    omega
  have hgcd_ge : b ^ p - 1 ≤ Int.gcd ((b : ℤ) * (b ^ e : ℤ) ^ u₁ - 1) ((b ^ e : ℤ) ^ p - 1) := by
    have hbp1 : 1 ≤ b ^ p := Nat.one_le_pow p b (by omega)
    have hcast : ((b ^ p - 1 : ℕ) : ℤ) = (b : ℤ) ^ p - 1 := by
      rw [Nat.cast_sub hbp1]
      simp
    rw [← hcast] at hgcd_dvd
    exact Nat.le_of_dvd hgcd_pos (Int.ofNat_dvd.mp hgcd_dvd)
  have hndvd : ¬ ((b ^ e : ℤ) ^ p - 1 ∣ (b : ℤ) * (b ^ e : ℤ) ^ u₁ - 1) := by
    have hb_lt_a : (b : ℤ) < (b ^ e : ℤ) := by
      have h1 : b ^ 1 < b ^ e := Nat.pow_lt_pow_right (by omega) (by omega)
      exact_mod_cast by simpa using h1
    have ha_pow_pos : (0 : ℤ) < (b ^ e : ℤ) ^ u₁ := by positivity
    have hpow_le : (b ^ e : ℤ) ^ u₁ ≤ (b ^ e : ℤ) ^ (p - 1) := by
      refine pow_le_pow_right₀ ?_ (by omega)
      have : 2 ≤ b ^ e := le_trans (by norm_num) (Nat.pow_le_pow_left hb 2 |>.trans (Nat.pow_le_pow_right (by omega) he))
      exact_mod_cast by omega
    have hlt_ap : (b : ℤ) * (b ^ e : ℤ) ^ u₁ - 1 < (b ^ e : ℤ) ^ p - 1 := by
      have h1 : (b : ℤ) * (b ^ e : ℤ) ^ u₁ < (b ^ e : ℤ) * (b ^ e : ℤ) ^ u₁ :=
        mul_lt_mul_of_pos_right hb_lt_a ha_pow_pos
      have h2 : (b ^ e : ℤ) * (b ^ e : ℤ) ^ u₁ ≤ (b ^ e : ℤ) * (b ^ e : ℤ) ^ (p - 1) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
      have h3 : (b ^ e : ℤ) * (b ^ e : ℤ) ^ (p - 1) = (b ^ e : ℤ) ^ p := by
        rw [← pow_succ', Nat.sub_add_cancel hp.one_lt.le]
      linarith
    have hpos_lhs : 0 < (b : ℤ) * (b ^ e : ℤ) ^ u₁ - 1 := by
      have h1 : (1 : ℤ) ≤ (b ^ e : ℤ) ^ u₁ :=
        one_le_pow₀ (by exact_mod_cast Nat.one_le_pow e b (by omega))
      nlinarith
    intro hdvd
    exact absurd (Int.le_of_dvd hpos_lhs hdvd) (not_le_of_gt hlt_ap)
  exact ⟨u₁, hu₁_pos, hu₁_lt, hndvd, hgcd_ge⟩

/-- **Theorem 1(4b)**: Sharpness at composite exponents `d ∣ n`:
`Int.gcd ((a : ℤ)^d - 1) ((a : ℤ)^n - 1) = a^d - 1`. -/
theorem composite_exponent_binomial_exponential_gcd
    {a d n : ℕ} (ha : 2 ≤ a) (_hd : 1 ≤ d) (_hdn_lt : d < n) (hdn : d ∣ n) :
    Int.gcd ((a : ℤ) ^ d - 1) ((a : ℤ) ^ n - 1) = a ^ d - 1 := by
  obtain ⟨k, hk⟩ := hdn
  have hdvd : (a : ℤ) ^ d - 1 ∣ (a : ℤ) ^ n - 1 := by
    rw [hk, pow_mul]
    simpa using sub_one_dvd_pow_sub_one ((a : ℤ) ^ d) k
  have had1 : 1 ≤ a ^ d := Nat.one_le_pow d a (by omega)
  have hcast : (a : ℤ) ^ d - 1 = ((a ^ d - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub had1]
    simp
  refine Nat.dvd_antisymm ?_ ?_
  · have hleft : ((Int.gcd ((a : ℤ) ^ d - 1) ((a : ℤ) ^ n - 1) : ℕ) : ℤ) ∣ ((a ^ d - 1 : ℕ) : ℤ) := by
      rw [← hcast]
      exact Int.gcd_dvd_left _ _
    exact Int.ofNat_dvd.mp hleft
  · exact Int.dvd_gcd (by rw [← hcast]) (by rw [← hcast]; exact hdvd)

/-- Quadratic integer ring `ℤ[α] ≅ ℤ[X] / (X^2 - P_L X + Q_L)` represented on `ℤ × ℤ`
with basis `{1, α}` where `α^2 = P_L * α - Q_L`. -/
@[ext]
structure QuadRing (P_L Q_L : ℤ) where
  fst : ℤ
  snd : ℤ

namespace QuadRing

instance (P_L Q_L : ℤ) : CommRing (QuadRing P_L Q_L) where
  add z w := ⟨z.1 + w.1, z.2 + w.2⟩
  add_assoc a b c := by
    ext
    · change (a.1 + b.1) + c.1 = a.1 + (b.1 + c.1); ring
    · change (a.2 + b.2) + c.2 = a.2 + (b.2 + c.2); ring
  zero := ⟨0, 0⟩
  zero_add a := by
    ext
    · change 0 + a.1 = a.1; ring
    · change 0 + a.2 = a.2; ring
  add_zero a := by
    ext
    · change a.1 + 0 = a.1; ring
    · change a.2 + 0 = a.2; ring
  nsmul n z := ⟨(n : ℤ) * z.1, (n : ℤ) * z.2⟩
  nsmul_zero a := by
    ext
    · change (0 : ℤ) * a.1 = 0; ring
    · change (0 : ℤ) * a.2 = 0; ring
  nsmul_succ n a := by
    ext
    · change ((n + 1 : ℕ) : ℤ) * a.1 = (n : ℤ) * a.1 + a.1; push_cast; ring
    · change ((n + 1 : ℕ) : ℤ) * a.2 = (n : ℤ) * a.2 + a.2; push_cast; ring
  neg z := ⟨-z.1, -z.2⟩
  sub z w := ⟨z.1 - w.1, z.2 - w.2⟩
  sub_eq_add_neg a b := by
    ext
    · change a.1 - b.1 = a.1 + -b.1; ring
    · change a.2 - b.2 = a.2 + -b.2; ring
  zsmul k z := ⟨k * z.1, k * z.2⟩
  zsmul_zero' a := by
    ext
    · change (0 : ℤ) * a.1 = 0; ring
    · change (0 : ℤ) * a.2 = 0; ring
  zsmul_succ' n a := by
    ext
    · change ((n.succ : ℕ) : ℤ) * a.1 = (n : ℤ) * a.1 + a.1; push_cast; ring
    · change ((n.succ : ℕ) : ℤ) * a.2 = (n : ℤ) * a.2 + a.2; push_cast; ring
  zsmul_neg' n a := by
    ext
    · change Int.negSucc n * a.1 = -(((n.succ : ℕ) : ℤ) * a.1)
      rw [Int.negSucc_eq]; push_cast; ring
    · change Int.negSucc n * a.2 = -(((n.succ : ℕ) : ℤ) * a.2)
      rw [Int.negSucc_eq]; push_cast; ring
  neg_add_cancel a := by
    ext
    · change -a.1 + a.1 = 0; ring
    · change -a.2 + a.2 = 0; ring
  add_comm a b := by
    ext
    · change a.1 + b.1 = b.1 + a.1; ring
    · change a.2 + b.2 = b.2 + a.2; ring
  mul z w := ⟨z.1 * w.1 - Q_L * z.2 * w.2, z.1 * w.2 + z.2 * w.1 + P_L * z.2 * w.2⟩
  left_distrib a b c := by
    ext
    · change a.1 * (b.1 + c.1) - Q_L * a.2 * (b.2 + c.2) =
        (a.1 * b.1 - Q_L * a.2 * b.2) + (a.1 * c.1 - Q_L * a.2 * c.2); ring
    · change a.1 * (b.2 + c.2) + a.2 * (b.1 + c.1) + P_L * a.2 * (b.2 + c.2) =
        (a.1 * b.2 + a.2 * b.1 + P_L * a.2 * b.2) + (a.1 * c.2 + a.2 * c.1 + P_L * a.2 * c.2); ring
  right_distrib a b c := by
    ext
    · change (a.1 + b.1) * c.1 - Q_L * (a.2 + b.2) * c.2 =
        (a.1 * c.1 - Q_L * a.2 * c.2) + (b.1 * c.1 - Q_L * b.2 * c.2); ring
    · change (a.1 + b.1) * c.2 + (a.2 + b.2) * c.1 + P_L * (a.2 + b.2) * c.2 =
        (a.1 * c.2 + a.2 * c.1 + P_L * a.2 * c.2) + (b.1 * c.2 + b.2 * c.1 + P_L * b.2 * c.2); ring
  zero_mul a := by
    ext
    · change 0 * a.1 - Q_L * 0 * a.2 = 0; ring
    · change 0 * a.2 + 0 * a.1 + P_L * 0 * a.2 = 0; ring
  mul_zero a := by
    ext
    · change a.1 * 0 - Q_L * a.2 * 0 = 0; ring
    · change a.1 * 0 + a.2 * 0 + P_L * a.2 * 0 = 0; ring
  mul_assoc a b c := by
    ext
    · change (a.1 * b.1 - Q_L * a.2 * b.2) * c.1 -
          Q_L * (a.1 * b.2 + a.2 * b.1 + P_L * a.2 * b.2) * c.2 =
        a.1 * (b.1 * c.1 - Q_L * b.2 * c.2) -
          Q_L * a.2 * (b.1 * c.2 + b.2 * c.1 + P_L * b.2 * c.2); ring
    · change (a.1 * b.1 - Q_L * a.2 * b.2) * c.2 +
          (a.1 * b.2 + a.2 * b.1 + P_L * a.2 * b.2) * c.1 +
          P_L * (a.1 * b.2 + a.2 * b.1 + P_L * a.2 * b.2) * c.2 =
        a.1 * (b.1 * c.2 + b.2 * c.1 + P_L * b.2 * c.2) +
          a.2 * (b.1 * c.1 - Q_L * b.2 * c.2) +
          P_L * a.2 * (b.1 * c.2 + b.2 * c.1 + P_L * b.2 * c.2); ring
  one := ⟨1, 0⟩
  one_mul a := by
    ext
    · change 1 * a.1 - Q_L * 0 * a.2 = a.1; ring
    · change 1 * a.2 + 0 * a.1 + P_L * 0 * a.2 = a.2; ring
  mul_one a := by
    ext
    · change a.1 * 1 - Q_L * a.2 * 0 = a.1; ring
    · change a.1 * 0 + a.2 * 1 + P_L * a.2 * 0 = a.2; ring
  natCast n := ⟨n, 0⟩
  natCast_zero := by ext <;> rfl
  natCast_succ n := by
    ext
    · change ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1; push_cast; ring
    · rfl
  intCast k := ⟨k, 0⟩
  intCast_ofNat n := by ext <;> rfl
  intCast_negSucc n := by ext <;> rfl
  mul_comm a b := by
    ext
    · change a.1 * b.1 - Q_L * a.2 * b.2 = b.1 * a.1 - Q_L * b.2 * a.2; ring
    · change a.1 * b.2 + a.2 * b.1 + P_L * a.2 * b.2 =
        b.1 * a.2 + b.2 * a.1 + P_L * b.2 * a.2; ring

lemma fst_zero {P_L Q_L : ℤ} : (0 : QuadRing P_L Q_L).1 = 0 := rfl
lemma snd_zero {P_L Q_L : ℤ} : (0 : QuadRing P_L Q_L).2 = 0 := rfl
lemma fst_one {P_L Q_L : ℤ} : (1 : QuadRing P_L Q_L).1 = 1 := rfl
lemma snd_one {P_L Q_L : ℤ} : (1 : QuadRing P_L Q_L).2 = 0 := rfl
lemma fst_add {P_L Q_L : ℤ} (z w : QuadRing P_L Q_L) : (z + w).1 = z.1 + w.1 := rfl
lemma snd_add {P_L Q_L : ℤ} (z w : QuadRing P_L Q_L) : (z + w).2 = z.2 + w.2 := rfl
lemma fst_sub {P_L Q_L : ℤ} (z w : QuadRing P_L Q_L) : (z - w).1 = z.1 - w.1 := rfl
lemma snd_sub {P_L Q_L : ℤ} (z w : QuadRing P_L Q_L) : (z - w).2 = z.2 - w.2 := rfl
lemma fst_mul {P_L Q_L : ℤ} (z w : QuadRing P_L Q_L) :
    (z * w).1 = z.1 * w.1 - Q_L * z.2 * w.2 := rfl
lemma snd_mul {P_L Q_L : ℤ} (z w : QuadRing P_L Q_L) :
    (z * w).2 = z.1 * w.2 + z.2 * w.1 + P_L * z.2 * w.2 := rfl
lemma fst_natCast {P_L Q_L : ℤ} (n : ℕ) : ((n : QuadRing P_L Q_L)).1 = n := rfl
lemma snd_natCast {P_L Q_L : ℤ} (n : ℕ) : ((n : QuadRing P_L Q_L)).2 = 0 := rfl
lemma fst_intCast {P_L Q_L : ℤ} (k : ℤ) : ((k : QuadRing P_L Q_L)).1 = k := rfl
lemma snd_intCast {P_L Q_L : ℤ} (k : ℤ) : ((k : QuadRing P_L Q_L)).2 = 0 := rfl

end QuadRing

/-- Norm `N(x + y α) = x^2 + P_L x y + Q_L y^2` on `QuadRing P_L Q_L`. -/
def quadNorm (P_L Q_L : ℤ) (z : QuadRing P_L Q_L) : ℤ :=
  z.1 ^ 2 + P_L * z.1 * z.2 + Q_L * z.2 ^ 2

theorem quadNorm_mul (P_L Q_L : ℤ) (z w : QuadRing P_L Q_L) :
    quadNorm P_L Q_L (z * w) = quadNorm P_L Q_L z * quadNorm P_L Q_L w := by
  simp only [quadNorm, QuadRing.fst_mul, QuadRing.snd_mul]
  ring

/-- The Galois conjugate `z ↦ (z.1 + P_L * z.2) - z.2 * α` as a ring homomorphism. -/
def quadConjHom (P_L Q_L : ℤ) : QuadRing P_L Q_L →+* QuadRing P_L Q_L where
  toFun z := ⟨z.1 + P_L * z.2, -z.2⟩
  map_one' := by ext <;> simp [QuadRing.fst_one, QuadRing.snd_one]
  map_mul' z w := by
    ext
    · simp only [QuadRing.fst_mul, QuadRing.snd_mul]; ring
    · simp only [QuadRing.snd_mul]; ring
  map_zero' := by ext <;> simp [QuadRing.fst_zero, QuadRing.snd_zero]
  map_add' z w := by
    ext
    · simp only [QuadRing.fst_add, QuadRing.snd_add]; ring
    · simp only [QuadRing.snd_add]; ring

lemma mul_quadConjHom (P_L Q_L : ℤ) (z : QuadRing P_L Q_L) :
    z * quadConjHom P_L Q_L z = (quadNorm P_L Q_L z : QuadRing P_L Q_L) := by
  ext
  · simp only [QuadRing.fst_mul, quadConjHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      quadNorm, QuadRing.fst_intCast]
    ring
  · simp only [QuadRing.snd_mul, quadConjHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      QuadRing.snd_intCast]
    ring

/-- The distinguished root `α = ⟨0, 1⟩` of `X^2 - P_L X + Q_L = 0` in `QuadRing P_L Q_L`. -/
def quadAlpha (P_L Q_L : ℤ) : QuadRing P_L Q_L := ⟨0, 1⟩

/-- The conjugate root `β = P_L - α = ⟨P_L, -1⟩` in `QuadRing P_L Q_L`. -/
def quadBeta (P_L Q_L : ℤ) : QuadRing P_L Q_L := ⟨P_L, -1⟩

lemma quadAlpha_add_quadBeta (P_L Q_L : ℤ) :
    quadAlpha P_L Q_L + quadBeta P_L Q_L = (P_L : QuadRing P_L Q_L) := by
  ext
  · simp [quadAlpha, quadBeta, QuadRing.fst_add, QuadRing.fst_intCast]
  · simp [quadAlpha, quadBeta, QuadRing.snd_add, QuadRing.snd_intCast]

lemma quadAlpha_mul_quadBeta (P_L Q_L : ℤ) :
    quadAlpha P_L Q_L * quadBeta P_L Q_L = (Q_L : QuadRing P_L Q_L) := by
  ext
  · simp [quadAlpha, quadBeta, QuadRing.fst_mul, QuadRing.fst_intCast]
  · simp [quadAlpha, quadBeta, QuadRing.snd_mul, QuadRing.snd_intCast]

lemma quadAlpha_sq (P_L Q_L : ℤ) :
    quadAlpha P_L Q_L ^ 2 = (P_L : QuadRing P_L Q_L) * quadAlpha P_L Q_L - (Q_L : QuadRing P_L Q_L) := by
  rw [sq]
  ext
  · simp [quadAlpha, QuadRing.fst_mul, QuadRing.fst_sub, QuadRing.fst_intCast, QuadRing.snd_intCast]
  · simp [quadAlpha, QuadRing.snd_mul, QuadRing.snd_sub, QuadRing.fst_intCast, QuadRing.snd_intCast]

lemma quadBeta_sq (P_L Q_L : ℤ) :
    quadBeta P_L Q_L ^ 2 = (P_L : QuadRing P_L Q_L) * quadBeta P_L Q_L - (Q_L : QuadRing P_L Q_L) := by
  rw [sq]
  ext
  · simp only [quadBeta, QuadRing.fst_mul, QuadRing.fst_sub, QuadRing.fst_intCast, QuadRing.snd_intCast]
    ring
  · simp only [quadBeta, QuadRing.snd_mul, QuadRing.snd_sub, QuadRing.fst_intCast, QuadRing.snd_intCast]
    ring

lemma quadConjHom_quadAlpha (P_L Q_L : ℤ) :
    quadConjHom P_L Q_L (quadAlpha P_L Q_L) = quadBeta P_L Q_L := by
  ext <;> simp [quadConjHom, quadAlpha, quadBeta]

lemma quadConjHom_quadBeta (P_L Q_L : ℤ) :
    quadConjHom P_L Q_L (quadBeta P_L Q_L) = quadAlpha P_L Q_L := by
  ext <;> simp [quadConjHom, quadAlpha, quadBeta]

/-- Lucas sequence of the first kind `U_n(P_L, Q_L)` satisfying `U_0 = 0, U_1 = 1, U_{n+2} = P_L U_{n+1} - Q_L U_n`. -/
def lucasU (P_L Q_L : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => P_L * lucasU P_L Q_L (n + 1) - Q_L * lucasU P_L Q_L n

lemma quadAlpha_pow_sub_quadBeta_pow (P_L Q_L : ℤ) (n : ℕ) :
    quadAlpha P_L Q_L ^ n - quadBeta P_L Q_L ^ n =
      (lucasU P_L Q_L n : QuadRing P_L Q_L) * (quadAlpha P_L Q_L - quadBeta P_L Q_L) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [lucasU]
    | 1 => simp [lucasU]
    | k + 2 =>
      have hk1 := ih (k + 1) (by omega)
      have hk0 := ih k (by omega)
      have ha2 : quadAlpha P_L Q_L ^ (k + 2) =
          (P_L : QuadRing P_L Q_L) * quadAlpha P_L Q_L ^ (k + 1) -
            (Q_L : QuadRing P_L Q_L) * quadAlpha P_L Q_L ^ k := by
        calc
          quadAlpha P_L Q_L ^ (k + 2) = quadAlpha P_L Q_L ^ 2 * quadAlpha P_L Q_L ^ k := by
            rw [← pow_add, add_comm 2 k]
          _ = ((P_L : QuadRing P_L Q_L) * quadAlpha P_L Q_L - (Q_L : QuadRing P_L Q_L)) *
                quadAlpha P_L Q_L ^ k := by rw [quadAlpha_sq]
          _ = (P_L : QuadRing P_L Q_L) * quadAlpha P_L Q_L ^ (k + 1) -
                (Q_L : QuadRing P_L Q_L) * quadAlpha P_L Q_L ^ k := by
            rw [pow_succ']; ring
      have hb2 : quadBeta P_L Q_L ^ (k + 2) =
          (P_L : QuadRing P_L Q_L) * quadBeta P_L Q_L ^ (k + 1) -
            (Q_L : QuadRing P_L Q_L) * quadBeta P_L Q_L ^ k := by
        calc
          quadBeta P_L Q_L ^ (k + 2) = quadBeta P_L Q_L ^ 2 * quadBeta P_L Q_L ^ k := by
            rw [← pow_add, add_comm 2 k]
          _ = ((P_L : QuadRing P_L Q_L) * quadBeta P_L Q_L - (Q_L : QuadRing P_L Q_L)) *
                quadBeta P_L Q_L ^ k := by rw [quadBeta_sq]
          _ = (P_L : QuadRing P_L Q_L) * quadBeta P_L Q_L ^ (k + 1) -
                (Q_L : QuadRing P_L Q_L) * quadBeta P_L Q_L ^ k := by
            rw [pow_succ']; ring
      rw [ha2, hb2]
      calc
        ((P_L : QuadRing P_L Q_L) * quadAlpha P_L Q_L ^ (k + 1) -
            (Q_L : QuadRing P_L Q_L) * quadAlpha P_L Q_L ^ k) -
          ((P_L : QuadRing P_L Q_L) * quadBeta P_L Q_L ^ (k + 1) -
            (Q_L : QuadRing P_L Q_L) * quadBeta P_L Q_L ^ k)
            = (P_L : QuadRing P_L Q_L) * (quadAlpha P_L Q_L ^ (k + 1) - quadBeta P_L Q_L ^ (k + 1)) -
                (Q_L : QuadRing P_L Q_L) * (quadAlpha P_L Q_L ^ k - quadBeta P_L Q_L ^ k) := by ring
        _ = (P_L : QuadRing P_L Q_L) *
              ((lucasU P_L Q_L (k + 1) : QuadRing P_L Q_L) * (quadAlpha P_L Q_L - quadBeta P_L Q_L)) -
              (Q_L : QuadRing P_L Q_L) *
                ((lucasU P_L Q_L k : QuadRing P_L Q_L) * (quadAlpha P_L Q_L - quadBeta P_L Q_L)) := by
          rw [hk1, hk0]
        _ = (lucasU P_L Q_L (k + 2) : QuadRing P_L Q_L) *
              (quadAlpha P_L Q_L - quadBeta P_L Q_L) := by
          simp only [lucasU, Int.cast_sub, Int.cast_mul]
          ring

private lemma lucasU_modEq_pow (P_L Q_L : ℤ) (n : ℕ) :
    lucasU P_L Q_L (n + 1) ≡ P_L ^ n [ZMOD Q_L] := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [lucasU]
    | 1 => simp [lucasU]
    | k + 2 =>
      have hk1 := ih (k + 1) (by omega)
      have hk0 := ih k (by omega)
      change P_L * lucasU P_L Q_L (k + 2) - Q_L * lucasU P_L Q_L (k + 1) ≡ P_L ^ (k + 2) [ZMOD Q_L]
      have h1 : P_L * lucasU P_L Q_L (k + 2) ≡ P_L * P_L ^ (k + 1) [ZMOD Q_L] :=
        (Int.ModEq.refl P_L).mul hk1
      have h2 : Q_L * lucasU P_L Q_L (k + 1) ≡ 0 [ZMOD Q_L] :=
        Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      have hsub := h1.sub h2
      simpa [pow_succ'] using hsub

private def henselRoot (P_L Q_L : ℤ) {ℓ : ℕ} (hℓ : Nat.Prime ℓ)
    (hcop : ¬ ((ℓ : ℤ) ∣ P_L)) (hℓQ : (ℓ : ℤ) ∣ Q_L) :
    ∀ N : ℕ, { t : ℤ // (ℓ : ℤ) ∣ t ∧ (ℓ : ℤ) ^ N ∣ t ^ 2 - P_L * t + Q_L }
  | 0 => ⟨0, dvd_zero _, by simp⟩
  | 1 => ⟨0, dvd_zero _, by simpa using hℓQ⟩
  | N + 2 =>
    let prev := henselRoot P_L Q_L hℓ hcop hℓQ (N + 1)
    let t := prev.1
    let ht_dvd : (ℓ : ℤ) ∣ t := prev.2.1
    let ht_cong : (ℓ : ℤ) ^ (N + 1) ∣ t ^ 2 - P_L * t + Q_L := prev.2.2
    let s : ℤ := (t ^ 2 - P_L * t + Q_L) / (ℓ : ℤ) ^ (N + 1)
    let d_int : ℤ := 2 * t - P_L
    let inv_d : ZMod ℓ := (d_int : ZMod ℓ)⁻¹
    let k : ℤ := (((-s : ZMod ℓ) * inv_d).val : ℕ)
    ⟨t + k * (ℓ : ℤ) ^ (N + 1),
      by
        exact dvd_add ht_dvd (dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero N)) k),
      by
        have : NeZero ℓ := ⟨hℓ.ne_zero⟩
        have : Fact (Nat.Prime ℓ) := ⟨hℓ⟩
        have hs : (ℓ : ℤ) ^ (N + 1) * s = t ^ 2 - P_L * t + Q_L :=
          Int.mul_ediv_cancel' ht_cong
        have hd_ndvd : ¬ ((ℓ : ℤ) ∣ d_int) := by
          intro hdvd
          apply hcop
          have h2t : (ℓ : ℤ) ∣ 2 * t := dvd_mul_of_dvd_right ht_dvd 2
          have hP : P_L = 2 * t - d_int := by simp [d_int]
          rw [hP]
          exact dvd_sub h2t hdvd
        have hd_ZMod_nz : (d_int : ZMod ℓ) ≠ 0 := fun h0 =>
          hd_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd d_int ℓ).mp h0)
        have hd_val_pos : 0 < (d_int : ZMod ℓ).val := by
          rw [Nat.pos_iff_ne_zero]
          intro hv0
          exact hd_ZMod_nz ((ZMod.val_eq_zero _).mp hv0)
        have hd_cop_val : Nat.Coprime (d_int : ZMod ℓ).val ℓ :=
          (hℓ.coprime_iff_not_dvd.mpr
            (Nat.not_dvd_of_pos_of_lt hd_val_pos (ZMod.val_lt _))).symm
        have hd_inv : (d_int : ZMod ℓ)⁻¹ * (d_int : ZMod ℓ) = 1 := by
          rw [mul_comm, ZMod.mul_inv_eq_gcd, hd_cop_val]
          simp
        have hlin_ZMod : ((s + k * d_int : ℤ) : ZMod ℓ) = 0 := by
          have hk_eq : ((k : ℤ) : ZMod ℓ) = (-s : ZMod ℓ) * (d_int : ZMod ℓ)⁻¹ := by
            simp [k, inv_d]
          push_cast
          rw [hk_eq, mul_assoc, hd_inv]
          ring
        have hlin_dvd : (ℓ : ℤ) ∣ s + k * d_int :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (s + k * d_int) ℓ).mp hlin_ZMod
        have hid : (t + k * (ℓ : ℤ) ^ (N + 1)) ^ 2 - P_L * (t + k * (ℓ : ℤ) ^ (N + 1)) + Q_L =
            (ℓ : ℤ) ^ (N + 1) * (s + k * d_int) + k ^ 2 * (ℓ : ℤ) ^ (2 * (N + 1)) := by
          calc
            (t + k * (ℓ : ℤ) ^ (N + 1)) ^ 2 - P_L * (t + k * (ℓ : ℤ) ^ (N + 1)) + Q_L
                = (t ^ 2 - P_L * t + Q_L) + k * (ℓ : ℤ) ^ (N + 1) * d_int +
                    k ^ 2 * ((ℓ : ℤ) ^ (N + 1)) ^ 2 := by simp [d_int]; ring
            _ = (ℓ : ℤ) ^ (N + 1) * s + k * (ℓ : ℤ) ^ (N + 1) * d_int +
                    k ^ 2 * (ℓ : ℤ) ^ (2 * (N + 1)) := by
              rw [hs, ← pow_mul]; ring
            _ = (ℓ : ℤ) ^ (N + 1) * (s + k * d_int) + k ^ 2 * (ℓ : ℤ) ^ (2 * (N + 1)) := by ring
        rw [hid]
        refine dvd_add ?_ ?_
        · rw [pow_succ]
          obtain ⟨q, hq⟩ := hlin_dvd
          rw [hq]
          exact ⟨q, by ring⟩
        · exact dvd_mul_of_dvd_right (pow_dvd_pow (ℓ : ℤ) (by omega)) _⟩

private def quadRingToZMod (P_L Q_L : ℤ) (m : ℕ) (t : ℤ)
    (ht : (m : ℤ) ∣ t ^ 2 - P_L * t + Q_L) :
    QuadRing P_L Q_L →+* ZMod m where
  toFun z := (z.1 + z.2 * t : ZMod m)
  map_one' := by simp [QuadRing.fst_one, QuadRing.snd_one]
  map_mul' z w := by
    have ht_ZMod : (t ^ 2 - P_L * t + Q_L : ZMod m) = 0 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at ht
      simpa using ht
    simp only [QuadRing.fst_mul, QuadRing.snd_mul]
    push_cast
    linear_combination -((z.2 : ZMod m) * (w.2 : ZMod m)) * ht_ZMod
  map_zero' := by simp [QuadRing.fst_zero, QuadRing.snd_zero]
  map_add' z w := by
    simp only [QuadRing.fst_add, QuadRing.snd_add]
    push_cast
    ring

private def quadRingToComplex (P_L Q_L : ℤ) (α : ℂ) (hα : α ^ 2 - P_L * α + Q_L = 0) :
    QuadRing P_L Q_L →+* ℂ where
  toFun z := (z.1 : ℂ) + (z.2 : ℂ) * α
  map_one' := by simp [QuadRing.fst_one, QuadRing.snd_one]
  map_mul' z w := by
    simp only [QuadRing.fst_mul, QuadRing.snd_mul]
    push_cast
    linear_combination -((z.2 : ℂ) * (w.2 : ℂ)) * hα
  map_zero' := by simp [QuadRing.fst_zero, QuadRing.snd_zero]
  map_add' z w := by
    simp only [QuadRing.fst_add, QuadRing.snd_add]
    push_cast
    ring

private lemma quadRing_dvd_norm_sub_norm {P_L Q_L : ℤ} {g : ℤ} {z w : QuadRing P_L Q_L}
    (h : (g : QuadRing P_L Q_L) ∣ z - w) :
    g ∣ quadNorm P_L Q_L z - quadNorm P_L Q_L w := by
  obtain ⟨q, hq⟩ := h
  have hz : z = w + (g : QuadRing P_L Q_L) * q := eq_add_of_sub_eq' hq
  rw [hz]
  simp only [quadNorm, QuadRing.fst_add, QuadRing.snd_add, QuadRing.fst_mul, QuadRing.snd_mul,
    QuadRing.fst_intCast, QuadRing.snd_intCast]
  refine ⟨2 * w.1 * q.1 + g * q.1 ^ 2 + P_L * w.1 * q.2 + P_L * q.1 * w.2 +
    P_L * g * q.1 * q.2 + 2 * Q_L * w.2 * q.2 + Q_L * g * q.2 ^ 2, ?_⟩
  ring

private lemma complex_quad_root_norm_le (P_L Q_L : ℤ) (α : ℂ)
    (hα : α ^ 2 - (P_L : ℂ) * α + (Q_L : ℂ) = 0) :
    ‖α‖ ≤ ((P_L.natAbs + Q_L.natAbs : ℕ) : ℝ) := by
  set R : ℝ := ((P_L.natAbs + Q_L.natAbs : ℕ) : ℝ)
  have hR_nonneg : 0 ≤ R := Nat.cast_nonneg _
  by_cases h1 : ‖α‖ ≤ 1
  · by_cases hR0 : 1 ≤ R
    · exact h1.trans hR0
    · have hPQ0 : P_L = 0 ∧ Q_L = 0 := by
        have hltR : R < 1 := lt_of_not_ge hR0
        have hlt : P_L.natAbs + Q_L.natAbs < 1 := by
          have hcast : ((P_L.natAbs + Q_L.natAbs : ℕ) : ℝ) < (1 : ℕ) := by simpa [R] using hltR
          exact_mod_cast hcast
        omega
      rw [hPQ0.1, hPQ0.2] at hα
      simp only [Int.cast_zero, zero_mul, sub_zero, add_zero, sq_eq_zero_iff] at hα
      simpa [hα] using hR_nonneg
  · have hgt1 : 1 < ‖α‖ := lt_of_not_ge h1
    have hsq : α ^ 2 = (P_L : ℂ) * α - (Q_L : ℂ) := by linear_combination hα
    have hnorm_sq : ‖α‖ ^ 2 ≤ R * ‖α‖ := by
      calc
        ‖α‖ ^ 2 = ‖α ^ 2‖ := (norm_pow α 2).symm
        _ = ‖(P_L : ℂ) * α - (Q_L : ℂ)‖ := by rw [hsq]
        _ ≤ ‖(P_L : ℂ) * α‖ + ‖(Q_L : ℂ)‖ := norm_sub_le _ _
        _ = (P_L.natAbs : ℝ) * ‖α‖ + (Q_L.natAbs : ℝ) := by
          simp [Complex.norm_intCast]
        _ ≤ (P_L.natAbs : ℝ) * ‖α‖ + (Q_L.natAbs : ℝ) * ‖α‖ := by
          refine add_le_add (le_refl _) ?_
          simpa using mul_le_mul_of_nonneg_left hgt1.le (Nat.cast_nonneg Q_L.natAbs)
        _ = R * ‖α‖ := by simp [R]; ring
    exact le_of_mul_le_mul_right (by simpa [sq] using hnorm_sq) (by positivity)

private lemma matrix_det_eq_add_erase {D : ℕ} (M : Matrix (Fin D) (Fin D) ℤ) (σ₀ : Equiv.Perm (Fin D)) :
    M.det = ((Equiv.Perm.sign σ₀ : ℤ) * ∏ j : Fin D, M (σ₀ j) j) +
      ∑ σ ∈ Finset.univ.erase σ₀, ((Equiv.Perm.sign σ : ℤ) * ∏ j : Fin D, M (σ j) j) := by
  rw [Matrix.det_apply]
  simp_rw [Units.smul_def, zsmul_eq_mul]
  exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ σ₀)).symm

private lemma M₂_padicVal_le_of_unique_max
    {ℓ D v_Q : ℕ} (hℓ : Nat.Prime ℓ) (hD_pos : 1 ≤ D) (_hvQ_pos : 1 ≤ v_Q)
    (α_Z β_Z : ℤ) (hαZ_nz : α_Z ≠ 0) (hαZ_val : padicValInt ℓ α_Z = v_Q)
    (hβZ_nz : β_Z ≠ 0) (hβZ_val : padicValInt ℓ β_Z = 0)
    (b₂ : Fin D → ℤ) (r_max : Fin D)
    (hb₂_max_nz : b₂ r_max ≠ 0) (hb₂_max_val : padicValInt ℓ (b₂ r_max) = 0)
    (hW₂_lt : ∀ r : Fin D, r ≠ r_max → b₂ r ≠ 0 →
      (D - r_max.1) * v_Q < D * padicValInt ℓ (b₂ r) + v_Q * (D - r.1)) :
    let M₂ : Matrix (Fin D) (Fin D) ℤ := Matrix.of fun i j =>
      if h : j.1 ≤ i.1 then α_Z * b₂ ⟨i.1 - j.1, by omega⟩
      else β_Z * b₂ ⟨i.1 + D - j.1, by omega⟩
    M₂.det ≠ 0 ∧ padicValInt ℓ M₂.det ≤ (D - r_max.1) * v_Q := by
  have : Fact (Nat.Prime ℓ) := ⟨hℓ⟩
  intro M₂
  let W₂_val : Fin D → ℕ := fun r => D * padicValInt ℓ (b₂ r) + v_Q * (D - r.1)
  set W₂_star : ℕ := (D - r_max.1) * v_Q
  have hW₂_max_eq : W₂_val r_max = W₂_star := by
    simp only [W₂_val, hb₂_max_val, mul_zero, zero_add, W₂_star, mul_comm]
  let rOf : Equiv.Perm (Fin D) → Fin D → Fin D := fun σ j =>
    if h : j.1 ≤ (σ j).1 then ⟨(σ j).1 - j.1, by omega⟩ else ⟨(σ j).1 + D - j.1, by omega⟩
  let σ_max := cyclicShiftEquiv hD_pos r_max
  have hr_max : ∀ j : Fin D, rOf σ_max j = r_max := by
    intro j
    have hj := j.isLt
    have hr := r_max.isLt
    simp only [rOf, σ_max, cyclicShiftEquiv, Equiv.coe_fn_mk]
    by_cases hsum : j.1 + r_max.1 < D
    · have hmod : (j.1 + r_max.1) % D = j.1 + r_max.1 := Nat.mod_eq_of_lt hsum
      have hle : j.1 ≤ (j.1 + r_max.1) % D := by omega
      simp only [hle, ↓reduceDIte]
      ext; dsimp only; omega
    · have hge : D ≤ j.1 + r_max.1 := Nat.le_of_not_lt hsum
      have hmod : (j.1 + r_max.1) % D = j.1 + r_max.1 - D := by
        conv_lhs =>
          rw [show j.1 + r_max.1 = (j.1 + r_max.1 - D) + D by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
      have hlt_j : ¬ j.1 ≤ (j.1 + r_max.1) % D := by omega
      simp only [hlt_j, ↓reduceDIte]
      ext; dsimp only; omega
  have hr_inj : ∀ σ : Equiv.Perm (Fin D), (∀ j, rOf σ j = r_max) → σ = σ_max := by
    intro σ hσ
    ext j
    have hσj := (σ j).isLt
    have hj := congrArg Fin.val (hσ j)
    simp only [σ_max, cyclicShiftEquiv, Equiv.coe_fn_mk]
    by_cases hle : j.1 ≤ (σ j).1
    · simp only [rOf, hle, ↓reduceDIte] at hj
      have h1 : (σ j).1 = j.1 + r_max.1 := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    · simp only [rOf, hle, ↓reduceDIte] at hj
      have hlt_j : (σ j).1 < j.1 := Nat.lt_of_not_ge hle
      have h1 : j.1 + r_max.1 = (σ j).1 + D := by omega
      conv_rhs =>
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hσj]
  have hsum_DrOf : ∀ σ : Equiv.Perm (Fin D),
      ∑ j : Fin D, (D - (rOf σ j).1) =
        (Finset.univ.filter (fun j : Fin D => j.1 ≤ (σ j).1)).card * D := by
    intro σ
    have hZ : ((∑ j : Fin D, (D - (rOf σ j).1) : ℕ) : ℤ) =
        ∑ j : Fin D, ((j.1 : ℤ) - ((σ j).1 : ℤ) + if j.1 ≤ (σ j).1 then (D : ℤ) else 0) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hlt := (rOf σ j).isLt
      rw [Nat.cast_sub hlt.le]
      simp only [rOf]
      by_cases h1 : j.1 ≤ (σ j).1
      · simp only [h1, ↓reduceDIte, ↓reduceIte, Nat.cast_sub h1]; ring
      · have hlt_j : (σ j).1 < j.1 := Nat.lt_of_not_ge h1
        simp only [h1, ↓reduceDIte, ↓reduceIte]
        rw [Nat.cast_sub (by omega), Nat.cast_add]; ring
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Equiv.sum_comp σ (fun j : Fin D => (j.1 : ℤ)),
      sub_self, zero_add, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul] at hZ
    exact_mod_cast hZ
  have hM₂_entry : ∀ i j : Fin D,
      M₂ i j = (if j.1 ≤ i.1 then α_Z else β_Z) *
        b₂ (if h : j.1 ≤ i.1 then ⟨i.1 - j.1, by omega⟩ else ⟨i.1 + D - j.1, by omega⟩) := fun i j => by
    by_cases h : j.1 ≤ i.1 <;> simp only [M₂, Matrix.of_apply, h, ↓reduceDIte, ↓reduceIte]
  have hprod_val : ∀ σ : Equiv.Perm (Fin D),
      (∀ j, b₂ (rOf σ j) ≠ 0) →
      D * padicValInt ℓ (∏ j : Fin D, M₂ (σ j) j) = ∑ j : Fin D, W₂_val (rOf σ j) := by
    intro σ hb_nz
    let k := (Finset.univ.filter (fun j : Fin D => j.1 ≤ (σ j).1)).card
    have hprod_eq : ∏ j : Fin D, M₂ (σ j) j = α_Z ^ k * β_Z ^ (D - k) * ∏ j : Fin D, b₂ (rOf σ j) := by
      have hM : ∀ j : Fin D, M₂ (σ j) j =
          (if j.1 ≤ (σ j).1 then α_Z else β_Z) * b₂ (rOf σ j) := fun j => by
        simpa only [rOf] using hM₂_entry (σ j) j
      simp_rw [hM, Finset.prod_mul_distrib]
      have hcard_c : (Finset.univ.filter (fun j : Fin D => ¬ j.1 ≤ (σ j).1)).card = D - k := by
        have hsum_card : k + (Finset.univ.filter (fun j : Fin D => ¬ j.1 ≤ (σ j).1)).card = D := by
          dsimp only [k]
          rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
          have h1 : ∀ j : Fin D,
              (if j.1 ≤ (σ j).1 then 1 else 0) + (if ¬ j.1 ≤ (σ j).1 then 1 else 0) = 1 :=
            fun j => by by_cases h : j.1 ≤ (σ j).1 <;> simp [h]
          simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        omega
      have hif_prod : (∏ j : Fin D, if j.1 ≤ (σ j).1 then α_Z else β_Z) = α_Z ^ k * β_Z ^ (D - k) := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hcard_c]
      rw [hif_prod]
    have hprod_b_nz : (∏ j : Fin D, b₂ (rOf σ j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => hb_nz j
    have hαβ_nz : α_Z ^ k * β_Z ^ (D - k) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hαZ_nz) (pow_ne_zero _ hβZ_nz)
    rw [hprod_eq, padicValInt.mul hαβ_nz hprod_b_nz,
      padicValInt.mul (pow_ne_zero _ hαZ_nz) (pow_ne_zero _ hβZ_nz),
      padicValInt_pow_eq _ hαZ_nz, padicValInt_pow_eq _ hβZ_nz, hβZ_val, mul_zero, add_zero, hαZ_val,
      padicValInt_prod_eq Finset.univ (fun j => b₂ (rOf σ j)) (fun j _ => hb_nz j),
      mul_add, ← mul_assoc, mul_comm D k, ← hsum_DrOf σ, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [W₂_val]
    ring
  set term : Equiv.Perm (Fin D) → ℤ := fun σ => (Equiv.Perm.sign σ : ℤ) * ∏ j : Fin D, M₂ (σ j) j
  have hstar_ndvd : ¬ ((ℓ : ℤ) ^ (W₂_star + 1) ∣ term σ_max) := by
    have hb_all : ∀ j : Fin D, b₂ (rOf σ_max j) ≠ 0 := fun j => by rw [hr_max j]; exact hb₂_max_nz
    have hval_eq : D * padicValInt ℓ (∏ j : Fin D, M₂ (σ_max j) j) = D * W₂_star := by
      rw [hprod_val σ_max hb_all]
      have hsumW : ∑ j : Fin D, W₂_val (rOf σ_max j) = ∑ _j : Fin D, W₂_star :=
        Finset.sum_congr rfl fun j _ => by rw [hr_max j, hW₂_max_eq]
      rw [hsumW, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hval_star : padicValInt ℓ (∏ j : Fin D, M₂ (σ_max j) j) = W₂_star :=
      Nat.eq_of_mul_eq_mul_left hD_pos hval_eq
    have hprod_nz : (∏ j : Fin D, M₂ (σ_max j) j) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      rw [show M₂ (σ_max j) j = (if j.1 ≤ (σ_max j).1 then α_Z else β_Z) * b₂ (rOf σ_max j) from
        by simpa only [rOf] using hM₂_entry (σ_max j) j]
      refine mul_ne_zero ?_ (hb_all j)
      by_cases hle : j.1 ≤ (σ_max j).1
      · simp only [hle, ↓reduceIte]; exact hαZ_nz
      · simp only [hle, ↓reduceIte]; exact hβZ_nz
    intro hdvd
    have hsign_unit : IsUnit ((Equiv.Perm.sign σ_max : ℤˣ) : ℤ) :=
      Units.isUnit (Equiv.Perm.sign σ_max)
    have hdvd_prod : (ℓ : ℤ) ^ (W₂_star + 1) ∣ ∏ j : Fin D, M₂ (σ_max j) j :=
      (IsUnit.dvd_mul_left hsign_unit).mp hdvd
    have hle := ((padicValInt_dvd_iff (W₂_star + 1) (∏ j : Fin D, M₂ (σ_max j) j)).mp hdvd_prod).resolve_left hprod_nz
    exact absurd (hval_star ▸ hle) (Nat.not_succ_le_self W₂_star)
  have hother_dvd : ∀ σ ∈ Finset.univ.erase σ_max, (ℓ : ℤ) ^ (W₂_star + 1) ∣ term σ := by
    intro σ hσ_mem
    have hσ_ne : σ ≠ σ_max := (Finset.mem_erase.mp hσ_mem).1
    by_cases hb_all : ∀ j : Fin D, b₂ (rOf σ j) ≠ 0
    · have hne_j : ∃ j₀ : Fin D, rOf σ j₀ ≠ r_max := by
        by_contra hall
        push Not at hall
        exact hσ_ne (hr_inj σ hall)
      obtain ⟨j₀, hj₀⟩ := hne_j
      have hle_all : ∀ j : Fin D, W₂_star ≤ W₂_val (rOf σ j) := fun j => by
        by_cases hj : rOf σ j = r_max
        · rw [hj, hW₂_max_eq]
        · exact (hW₂_lt (rOf σ j) hj (hb_all j)).le
      have hlt_j0 : W₂_star < W₂_val (rOf σ j₀) := hW₂_lt (rOf σ j₀) hj₀ (hb_all j₀)
      have hsum_lt : D * W₂_star < ∑ j : Fin D, W₂_val (rOf σ j) := by
        have h1 : (∑ _j : Fin D, W₂_star) < ∑ j : Fin D, W₂_val (rOf σ j) :=
          Finset.sum_lt_sum (fun j _ => hle_all j) ⟨j₀, Finset.mem_univ j₀, hlt_j0⟩
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using h1
      rw [← hprod_val σ hb_all] at hsum_lt
      have hval_lt : W₂_star < padicValInt ℓ (∏ j : Fin D, M₂ (σ j) j) :=
        Nat.lt_of_mul_lt_mul_left hsum_lt
      have hdvd_prod : (ℓ : ℤ) ^ (W₂_star + 1) ∣ ∏ j : Fin D, M₂ (σ j) j :=
        (padicValInt_dvd_iff (W₂_star + 1) _).mpr (Or.inr hval_lt)
      exact dvd_mul_of_dvd_right hdvd_prod _
    · push Not at hb_all
      obtain ⟨j₀, hj₀⟩ := hb_all
      have hprod_zero : (∏ j : Fin D, M₂ (σ j) j) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        have hMj0 : M₂ (σ j₀) j₀ = (if j₀.1 ≤ (σ j₀).1 then α_Z else β_Z) * b₂ (rOf σ j₀) := by
          simpa only [rOf] using hM₂_entry (σ j₀) j₀
        rw [hMj0, hj₀, mul_zero]
      dsimp only [term]
      rw [hprod_zero, mul_zero]
      exact dvd_zero _
  have hsum_dvd : (ℓ : ℤ) ^ (W₂_star + 1) ∣ ∑ σ ∈ Finset.univ.erase σ_max, term σ :=
    Finset.dvd_sum hother_dvd
  have hM₂_ndvd : ¬ ((ℓ : ℤ) ^ (W₂_star + 1) ∣ M₂.det) := by
    intro hdvd
    apply hstar_ndvd
    have hdet_eq : M₂.det = term σ_max + ∑ σ ∈ Finset.univ.erase σ_max, term σ :=
      matrix_det_eq_add_erase M₂ σ_max
    rw [show term σ_max = M₂.det - ∑ σ ∈ Finset.univ.erase σ_max, term σ by
      rw [hdet_eq, add_sub_cancel_right]]
    exact dvd_sub hdvd hsum_dvd
  have hM₂_nz : M₂.det ≠ 0 := fun h0 => hM₂_ndvd (by rw [h0]; exact dvd_zero _)
  refine ⟨hM₂_nz, ?_⟩
  by_contra hlt
  have hge : W₂_star + 1 ≤ padicValInt ℓ M₂.det := Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)
  exact hM₂_ndvd ((padicValInt_dvd_iff (W₂_star + 1) M₂.det).mpr (Or.inr hge))

private lemma complex_Mhom_det_norm_le
    {P_L Q_L : ℤ} {w H D K_max : ℕ} (hD_pos : 1 ≤ D)
    (c : Fin w → ℤ) (hc : ∀ k : Fin w, (c k).natAbs ≤ H)
    (m : Fin w → ℕ) (hm_div_le : ∀ k : Fin w, m k / D ≤ K_max)
    (R0 : ℝ) (hR0_nonneg : 0 ≤ R0)
    (ψ : QuadRing P_L Q_L →+* ℂ)
    (hψα : ‖ψ (quadAlpha P_L Q_L)‖ ≤ R0) (hψβ : ‖ψ (quadBeta P_L Q_L)‖ ≤ R0) :
    let b_hom : Fin D → QuadRing P_L Q_L := fun r =>
      ∑ j : Fin w with m j % D = r.1, (c j : QuadRing P_L Q_L) *
        quadAlpha P_L Q_L ^ (m j / D) * quadBeta P_L Q_L ^ (K_max - m j / D)
    let Mhom : Matrix (Fin D) (Fin D) (QuadRing P_L Q_L) := Matrix.of fun i j =>
      if h : j.1 ≤ i.1 then quadBeta P_L Q_L * b_hom ⟨i.1 - j.1, by omega⟩
      else quadAlpha P_L Q_L * b_hom ⟨i.1 + D - j.1, by omega⟩
    ‖ψ Mhom.det‖ ≤ (w * H : ℝ) ^ D * R0 ^ (D * (K_max + 1)) := by
  intro b_hom Mhom
  rw [RingHom.map_det, Matrix.det_apply]
  simp_rw [Units.smul_def, zsmul_eq_mul]
  calc
    ‖∑ σ : Equiv.Perm (Fin D),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j : Fin D, ψ (Mhom (σ j) j)‖
        ≤ ∑ σ : Equiv.Perm (Fin D),
            ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j : Fin D, ψ (Mhom (σ j) j)‖ :=
      norm_sum_le _ _
    _ = ∑ σ : Equiv.Perm (Fin D), ∏ j : Fin D, ‖ψ (Mhom (σ j) j)‖ := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [norm_mul, hsign, one_mul, norm_prod]
    _ = ∑ f ∈ (Finset.univ : Finset (Equiv.Perm (Fin D))).image
          (fun σ : Equiv.Perm (Fin D) => (σ : Fin D → Fin D)),
          ∏ j : Fin D, ‖ψ (Mhom (f j) j)‖ := by
      symm
      exact Finset.sum_image (f := fun f : Fin D → Fin D => ∏ j : Fin D, ‖ψ (Mhom (f j) j)‖)
        (fun σ₁ _ σ₂ _ h => Equiv.ext (congrFun h))
    _ ≤ ∑ f : Fin D → Fin D, ∏ j : Fin D, ‖ψ (Mhom (f j) j)‖ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
      intro f _ _
      exact Finset.prod_nonneg fun j _ => norm_nonneg _
    _ = ∏ j : Fin D, ∑ i : Fin D, ‖ψ (Mhom i j)‖ :=
      (Fintype.prod_sum (fun j i => ‖ψ (Mhom i j)‖)).symm
    _ ≤ (w * H : ℝ) ^ D * R0 ^ (D * (K_max + 1)) := by
      have hcol : ∀ j : Fin D, ∑ i : Fin D, ‖ψ (Mhom i j)‖ ≤ (w * H : ℝ) * R0 ^ (K_max + 1) := by
        intro j
        have hreidx : ∑ i : Fin D, ‖ψ (Mhom i j)‖ =
            ∑ r : Fin D, ‖ψ (Mhom (cyclicShiftEquiv hD_pos j r) j)‖ :=
          (Equiv.sum_comp (cyclicShiftEquiv hD_pos j) (fun i => ‖ψ (Mhom i j)‖)).symm
        rw [hreidx]
        have hbucket : ∀ r : Fin D,
            ‖ψ (Mhom (cyclicShiftEquiv hD_pos j r) j)‖ ≤
              ∑ k ∈ (Finset.univ : Finset (Fin w)).filter (fun k => m k % D = r.1),
                (H : ℝ) * R0 ^ (K_max + 1) := by
          intro r
          have hj := j.isLt
          have hr := r.isLt
          have hbr_le : ‖ψ (b_hom r)‖ ≤
              ∑ k ∈ (Finset.univ : Finset (Fin w)).filter (fun k => m k % D = r.1),
                (H : ℝ) * R0 ^ K_max := by
            simp only [b_hom, map_sum]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            simp only [map_mul, map_pow, map_intCast, norm_mul, norm_pow]
            have hc_le : ‖(c k : ℂ)‖ ≤ (H : ℝ) := by
              rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
              exact_mod_cast hc k
            have hpow_le : ‖ψ (quadAlpha P_L Q_L)‖ ^ (m k / D) *
                ‖ψ (quadBeta P_L Q_L)‖ ^ (K_max - m k / D) ≤ R0 ^ K_max := by
              have h1 : ‖ψ (quadAlpha P_L Q_L)‖ ^ (m k / D) ≤ R0 ^ (m k / D) :=
                pow_le_pow_left₀ (norm_nonneg _) hψα _
              have h2 : ‖ψ (quadBeta P_L Q_L)‖ ^ (K_max - m k / D) ≤ R0 ^ (K_max - m k / D) :=
                pow_le_pow_left₀ (norm_nonneg _) hψβ _
              calc
                ‖ψ (quadAlpha P_L Q_L)‖ ^ (m k / D) * ‖ψ (quadBeta P_L Q_L)‖ ^ (K_max - m k / D)
                    ≤ R0 ^ (m k / D) * R0 ^ (K_max - m k / D) :=
                  mul_le_mul h1 h2 (pow_nonneg (norm_nonneg _) _) (pow_nonneg hR0_nonneg _)
                _ = R0 ^ (m k / D + (K_max - m k / D)) := (pow_add R0 _ _).symm
                _ = R0 ^ K_max := by rw [Nat.add_sub_of_le (hm_div_le k)]
            calc
              ‖(c k : ℂ)‖ * ‖ψ (quadAlpha P_L Q_L)‖ ^ (m k / D) * ‖ψ (quadBeta P_L Q_L)‖ ^ (K_max - m k / D)
                  = ‖(c k : ℂ)‖ * (‖ψ (quadAlpha P_L Q_L)‖ ^ (m k / D) * ‖ψ (quadBeta P_L Q_L)‖ ^ (K_max - m k / D)) := by ring
              _ ≤ (H : ℝ) * R0 ^ K_max :=
                mul_le_mul hc_le hpow_le (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))
                  (Nat.cast_nonneg H)
          by_cases hsum : j.1 + r.1 < D
          · have hmod : (r.1 + j.1) % D = j.1 + r.1 := by
              rw [Nat.add_comm]
              exact Nat.mod_eq_of_lt hsum
            have hle : j.1 ≤ (r.1 + j.1) % D := by omega
            have heq_r : (⟨(r.1 + j.1) % D - j.1, by omega⟩ : Fin D) = r := by
              ext; dsimp only; omega
            simp only [cyclicShiftEquiv, Equiv.coe_fn_mk, Mhom, Matrix.of_apply, hle, ↓reduceDIte,
              heq_r, map_mul, norm_mul]
            calc
              ‖ψ (quadBeta P_L Q_L)‖ * ‖ψ (b_hom r)‖ ≤ R0 * ∑ k ∈ (Finset.univ : Finset (Fin w)).filter (fun k => m k % D = r.1),
                  (H : ℝ) * R0 ^ K_max :=
                mul_le_mul hψβ hbr_le (norm_nonneg _) hR0_nonneg
              _ = ∑ k ∈ (Finset.univ : Finset (Fin w)).filter (fun k => m k % D = r.1),
                  (H : ℝ) * R0 ^ (K_max + 1) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [pow_succ]; ring
          · have hge : D ≤ j.1 + r.1 := Nat.le_of_not_lt hsum
            have hmod : (r.1 + j.1) % D = j.1 + r.1 - D := by
              rw [Nat.add_comm]
              conv_lhs =>
                rw [show j.1 + r.1 = (j.1 + r.1 - D) + D by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
            have hlt_j : ¬ j.1 ≤ (r.1 + j.1) % D := by omega
            have heq_r : (⟨(r.1 + j.1) % D + D - j.1, by omega⟩ : Fin D) = r := by
              ext; dsimp only; omega
            simp only [cyclicShiftEquiv, Equiv.coe_fn_mk, Mhom, Matrix.of_apply, hlt_j, ↓reduceDIte,
              heq_r, map_mul, norm_mul]
            calc
              ‖ψ (quadAlpha P_L Q_L)‖ * ‖ψ (b_hom r)‖ ≤ R0 * ∑ k ∈ (Finset.univ : Finset (Fin w)).filter (fun k => m k % D = r.1),
                  (H : ℝ) * R0 ^ K_max :=
                mul_le_mul hψα hbr_le (norm_nonneg _) hR0_nonneg
              _ = ∑ k ∈ (Finset.univ : Finset (Fin w)).filter (fun k => m k % D = r.1),
                  (H : ℝ) * R0 ^ (K_max + 1) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [pow_succ]; ring
        calc
          ∑ r : Fin D, ‖ψ (Mhom (cyclicShiftEquiv hD_pos j r) j)‖
              ≤ ∑ r : Fin D, ∑ k ∈ (Finset.univ : Finset (Fin w)).filter (fun k => m k % D = r.1),
                  (H : ℝ) * R0 ^ (K_max + 1) := Finset.sum_le_sum fun r _ => hbucket r
          _ = ∑ _k : Fin w, (H : ℝ) * R0 ^ (K_max + 1) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun k => (⟨m k % D, Nat.mod_lt _ hD_pos⟩ : Fin D))
              (t := (Finset.univ : Finset (Fin D))) (fun _ _ => Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun r _ => ?_
            refine Finset.sum_congr (by ext k; simp [Fin.ext_iff]) (fun _ _ => rfl)
          _ = (w * H : ℝ) * R0 ^ (K_max + 1) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      calc
        ∏ j : Fin D, ∑ i : Fin D, ‖ψ (Mhom i j)‖
            ≤ ((w * H : ℝ) * R0 ^ (K_max + 1)) ^ (Finset.univ : Finset (Fin D)).card :=
          prod_le_pow_of_nonneg Finset.univ _ _ (fun j _ => Finset.sum_nonneg fun i _ => norm_nonneg _)
            (fun j _ => hcol j)
        _ = ((w * H : ℝ) * R0 ^ (K_max + 1)) ^ D := by simp
        _ = (w * H : ℝ) ^ D * R0 ^ (D * (K_max + 1)) := by
          rw [mul_pow, ← pow_mul, mul_comm (K_max + 1) D]

private lemma quadRing_hadj_cong
    {P_L Q_L : ℤ} {g D f : ℕ} (hD_pos : 1 ≤ D)
    (b_hom : Fin D → QuadRing P_L Q_L)
    (hXY_cong : (g : QuadRing P_L Q_L) ∣ quadBeta P_L Q_L * (quadAlpha P_L Q_L ^ f) ^ D -
        quadAlpha P_L Q_L * (quadBeta P_L Q_L ^ f) ^ D) :
    let X : QuadRing P_L Q_L := quadAlpha P_L Q_L ^ f
    let Y : QuadRing P_L Q_L := quadBeta P_L Q_L ^ f
    let S_hom : QuadRing P_L Q_L := ∑ r : Fin D, b_hom r * X ^ r.1 * Y ^ (D - 1 - r.1)
    let Mhom : Matrix (Fin D) (Fin D) (QuadRing P_L Q_L) := Matrix.of fun i j =>
      if h : j.1 ≤ i.1 then quadBeta P_L Q_L * b_hom ⟨i.1 - j.1, by omega⟩
      else quadAlpha P_L Q_L * b_hom ⟨i.1 + D - j.1, by omega⟩
    ∃ K0 : QuadRing P_L Q_L,
      (g : QuadRing P_L Q_L) ∣ Mhom.det * Y ^ (2 * (D - 1)) - S_hom * K0 := by
  intro X Y S_hom Mhom
  let v : Fin D → QuadRing P_L Q_L := fun j => X ^ j.1 * Y ^ (D - 1 - j.1)
  have hrow : ∀ i : Fin D,
      (g : QuadRing P_L Q_L) ∣ (Mhomᵀ *ᵥ v) i * Y ^ (D - 1) -
        quadBeta P_L Q_L * (X ^ i.1 * Y ^ (D - 1 - i.1)) * S_hom := by
    intro i
    have hreidx : (Mhomᵀ *ᵥ v) i = ∑ r : Fin D,
        Mhom (cyclicShiftEquiv hD_pos i r) i * v (cyclicShiftEquiv hD_pos i r) := by
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct]
      exact (Equiv.sum_comp (cyclicShiftEquiv hD_pos i) (fun j => Mhom j i * v j)).symm
    rw [hreidx, Finset.sum_mul]
    have hS_mul : quadBeta P_L Q_L * (X ^ i.1 * Y ^ (D - 1 - i.1)) * S_hom =
        ∑ r : Fin D, quadBeta P_L Q_L * (X ^ i.1 * Y ^ (D - 1 - i.1)) * (b_hom r * X ^ r.1 * Y ^ (D - 1 - r.1)) :=
      Finset.mul_sum _ _ _
    rw [hS_mul, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun r _ => ?_
    have hi := i.isLt
    have hr := r.isLt
    set s : Fin D := cyclicShiftEquiv hD_pos i r
    dsimp only [Mhom, Matrix.of_apply, v]
    by_cases hsum : i.1 + r.1 < D
    · have hs_val : s.1 = i.1 + r.1 := by
        dsimp only [s, cyclicShiftEquiv, Equiv.coe_fn_mk]
        rw [Nat.add_comm, Nat.mod_eq_of_lt hsum]
      have hle : i.1 ≤ s.1 := by omega
      split_ifs
      have heq : (⟨s.1 - i.1, by omega⟩ : Fin D) = r := Fin.ext (by dsimp only; rw [hs_val]; omega)
      rw [heq, hs_val]
      have hpowX : X ^ (i.1 + r.1) = X ^ i.1 * X ^ r.1 := pow_add X _ _
      have hpowY : Y ^ (D - 1 - (i.1 + r.1)) * Y ^ (D - 1) = Y ^ (D - 1 - i.1) * Y ^ (D - 1 - r.1) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      have hz : quadBeta P_L Q_L * b_hom r * (X ^ (i.1 + r.1) * Y ^ (D - 1 - (i.1 + r.1))) * Y ^ (D - 1) -
          quadBeta P_L Q_L * (X ^ i.1 * Y ^ (D - 1 - i.1)) * (b_hom r * X ^ r.1 * Y ^ (D - 1 - r.1)) = 0 := by
        calc
          quadBeta P_L Q_L * b_hom r * (X ^ (i.1 + r.1) * Y ^ (D - 1 - (i.1 + r.1))) * Y ^ (D - 1) -
              quadBeta P_L Q_L * (X ^ i.1 * Y ^ (D - 1 - i.1)) * (b_hom r * X ^ r.1 * Y ^ (D - 1 - r.1))
              = quadBeta P_L Q_L * b_hom r * X ^ (i.1 + r.1) * (Y ^ (D - 1 - (i.1 + r.1)) * Y ^ (D - 1)) -
                  quadBeta P_L Q_L * b_hom r * (X ^ i.1 * X ^ r.1) * (Y ^ (D - 1 - i.1) * Y ^ (D - 1 - r.1)) := by ring
          _ = 0 := by rw [hpowX, hpowY]; ring
      rw [hz]
      exact dvd_zero _
    · have hge : D ≤ i.1 + r.1 := Nat.le_of_not_lt hsum
      have hs_val : s.1 = i.1 + r.1 - D := by
        dsimp only [s, cyclicShiftEquiv, Equiv.coe_fn_mk]
        rw [show r.1 + i.1 = (i.1 + r.1 - D) + D by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have hlt_i : ¬ i.1 ≤ s.1 := by omega
      split_ifs
      have heq : (⟨s.1 + D - i.1, by omega⟩ : Fin D) = r := Fin.ext (by dsimp only; rw [hs_val]; omega)
      rw [heq, hs_val]
      have hpowX : X ^ (i.1 + r.1 - D) * X ^ D = X ^ i.1 * X ^ r.1 := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hpowY : Y ^ (D - 1 - (i.1 + r.1 - D)) * Y ^ (D - 1) =
          Y ^ D * (Y ^ (D - 1 - i.1) * Y ^ (D - 1 - r.1)) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      have hid : quadAlpha P_L Q_L * b_hom r * (X ^ (i.1 + r.1 - D) * Y ^ (D - 1 - (i.1 + r.1 - D))) * Y ^ (D - 1) -
          quadBeta P_L Q_L * (X ^ i.1 * Y ^ (D - 1 - i.1)) * (b_hom r * X ^ r.1 * Y ^ (D - 1 - r.1)) =
          -(b_hom r * X ^ (i.1 + r.1 - D) * (Y ^ (D - 1 - i.1) * Y ^ (D - 1 - r.1)) *
            (quadBeta P_L Q_L * X ^ D - quadAlpha P_L Q_L * Y ^ D)) := by
        calc
          quadAlpha P_L Q_L * b_hom r * (X ^ (i.1 + r.1 - D) * Y ^ (D - 1 - (i.1 + r.1 - D))) * Y ^ (D - 1) -
              quadBeta P_L Q_L * (X ^ i.1 * Y ^ (D - 1 - i.1)) * (b_hom r * X ^ r.1 * Y ^ (D - 1 - r.1))
              = quadAlpha P_L Q_L * b_hom r * X ^ (i.1 + r.1 - D) * (Y ^ (D - 1 - (i.1 + r.1 - D)) * Y ^ (D - 1)) -
                  quadBeta P_L Q_L * b_hom r * (X ^ i.1 * X ^ r.1) * (Y ^ (D - 1 - i.1) * Y ^ (D - 1 - r.1)) := by ring
          _ = quadAlpha P_L Q_L * b_hom r * X ^ (i.1 + r.1 - D) * (Y ^ D * (Y ^ (D - 1 - i.1) * Y ^ (D - 1 - r.1))) -
                quadBeta P_L Q_L * b_hom r * (X ^ (i.1 + r.1 - D) * X ^ D) * (Y ^ (D - 1 - i.1) * Y ^ (D - 1 - r.1)) := by
            rw [hpowY, hpowX]
          _ = -(b_hom r * X ^ (i.1 + r.1 - D) * (Y ^ (D - 1 - i.1) * Y ^ (D - 1 - r.1)) *
                (quadBeta P_L Q_L * X ^ D - quadAlpha P_L Q_L * Y ^ D)) := by ring
      rw [hid]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right hXY_cong _)
  let i0 : Fin D := ⟨0, hD_pos⟩
  let K0 : QuadRing P_L Q_L := ∑ i : Fin D, Mhomᵀ.adjugate i0 i * (quadBeta P_L Q_L * (X ^ i.1 * Y ^ (D - 1 - i.1)))
  refine ⟨K0, ?_⟩
  have hadj : (Mhomᵀ.adjugate *ᵥ (Mhomᵀ *ᵥ v)) i0 * Y ^ (D - 1) = Mhom.det * Y ^ (2 * (D - 1)) := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    have hv0 : v i0 = Y ^ (D - 1) := by simp [v, i0]
    rw [hv0, mul_assoc, ← pow_add, ← two_mul]
  rw [← hadj]
  have hLHS : (Mhomᵀ.adjugate *ᵥ (Mhomᵀ *ᵥ v)) i0 * Y ^ (D - 1) - S_hom * K0 =
      ∑ i : Fin D, Mhomᵀ.adjugate i0 i * ((Mhomᵀ *ᵥ v) i * Y ^ (D - 1) -
        quadBeta P_L Q_L * (X ^ i.1 * Y ^ (D - 1 - i.1)) * S_hom) := by
    change (∑ i : Fin D, Mhomᵀ.adjugate i0 i * (Mhomᵀ *ᵥ v) i) * Y ^ (D - 1) -
        S_hom * (∑ i : Fin D, Mhomᵀ.adjugate i0 i * (quadBeta P_L Q_L * (X ^ i.1 * Y ^ (D - 1 - i.1)))) = _
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hLHS]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hrow i) _

private lemma M₁_det_ndvd
    {ℓ D w K_max : ℕ} (hℓ : Nat.Prime ℓ) (hD_pos : 1 ≤ D)
    (c : Fin w → ℤ) (hc : ∀ j : Fin w, ¬ ((ℓ : ℤ) ∣ c j))
    (m : Fin w → ℕ) (hm_inj : Function.Injective m)
    (j_min : Fin w) (hm_min_zero : m j_min = 0)
    (α_Z β_Z : ℤ) (hαZ_dvd : (ℓ : ℤ) ∣ α_Z) (hβZ_ndvd : ¬ ((ℓ : ℤ) ∣ β_Z)) :
    let b₁ : Fin D → ℤ := fun r =>
      ∑ j : Fin w with m j % D = r.1, c j * α_Z ^ (m j / D) * β_Z ^ (K_max - m j / D)
    let M₁ : Matrix (Fin D) (Fin D) ℤ := Matrix.of fun i j =>
      if h : j.1 ≤ i.1 then β_Z * b₁ ⟨i.1 - j.1, by omega⟩
      else α_Z * b₁ ⟨i.1 + D - j.1, by omega⟩
    ¬ ((ℓ : ℤ) ∣ M₁.det) := by
  intro b₁ M₁
  have hℓ_int : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  let r0 : Fin D := ⟨0, hD_pos⟩
  have hb₁_0_ndvd : ¬ ((ℓ : ℤ) ∣ b₁ r0) := by
    let S0 := (Finset.univ : Finset (Fin w)).filter (fun j => m j % D = 0)
    have hj_min_mem : j_min ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hm_min_zero]⟩
    let t₁ : Fin w → ℤ := fun j => c j * α_Z ^ (m j / D) * β_Z ^ (K_max - m j / D)
    have hterm0 : ¬ ((ℓ : ℤ) ∣ t₁ j_min) := by
      simp only [t₁, hm_min_zero, Nat.zero_div, pow_zero, mul_one]
      intro hdvd
      rcases hℓ_int.dvd_or_dvd hdvd with h1 | h2
      · exact hc j_min h1
      · exact hβZ_ndvd (hℓ_int.dvd_of_dvd_pow h2)
    have hrest_dvd : (ℓ : ℤ) ∣ ∑ j ∈ S0.erase j_min, t₁ j := by
      refine Finset.dvd_sum fun j hj => ?_
      have hj_ne : j ≠ j_min := (Finset.mem_erase.mp hj).1
      have hj_mod : m j % D = 0 := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
      have hm_pos : 0 < m j := by
        have := hm_inj.ne hj_ne
        omega
      have hq_pos : 1 ≤ m j / D := by
        have hdiv := Nat.div_add_mod (m j) D
        rw [hj_mod, add_zero] at hdiv
        by_contra h0
        have hz : m j / D = 0 := Nat.eq_zero_of_not_pos h0
        rw [hz, mul_zero] at hdiv
        omega
      have hα_dvd : (ℓ : ℤ) ∣ α_Z ^ (m j / D) :=
        dvd_trans hαZ_dvd (dvd_pow_self _ (by omega))
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hα_dvd _) _
    have hb_eq : b₁ r0 = t₁ j_min + ∑ j ∈ S0.erase j_min, t₁ j :=
      (Finset.add_sum_erase S0 t₁ hj_min_mem).symm
    intro hdvd
    apply hterm0
    rw [show t₁ j_min = b₁ r0 - ∑ j ∈ S0.erase j_min, t₁ j by linarith]
    exact dvd_sub hdvd hrest_dvd
  rw [Matrix.det_apply]
  simp_rw [Units.smul_def, zsmul_eq_mul]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Equiv.Perm (Fin D)))]
  have hid_ndvd : ¬ ((ℓ : ℤ) ∣ (Equiv.Perm.sign (1 : Equiv.Perm (Fin D)) : ℤ) * ∏ j : Fin D, M₁ ((1 : Equiv.Perm (Fin D)) j) j) := by
    simp only [Equiv.Perm.sign_one, Units.val_one, one_mul, Equiv.Perm.coe_one, id_eq]
    have hdiag : ∏ j : Fin D, M₁ j j = (β_Z * b₁ r0) ^ D := by
      have hM : ∀ j : Fin D, M₁ j j = β_Z * b₁ r0 := fun j => by
        simp only [M₁, Matrix.of_apply, le_refl, ↓reduceDIte]
        congr 2
        ext; simp [r0]
      simp [hM, Finset.prod_const, Finset.card_univ]
    rw [hdiag]
    intro hdvd
    have h1 := hℓ_int.dvd_of_dvd_pow hdvd
    rcases hℓ_int.dvd_or_dvd h1 with hβ | hb
    · exact hβZ_ndvd hβ
    · exact hb₁_0_ndvd hb
  have hother_dvd : ∀ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin D)),
      (ℓ : ℤ) ∣ (Equiv.Perm.sign σ : ℤ) * ∏ j : Fin D, M₁ (σ j) j := by
    intro σ hσ_mem
    have hσ_ne : σ ≠ 1 := (Finset.mem_erase.mp hσ_mem).1
    have hex_lt : ∃ j₀ : Fin D, (σ j₀).1 < j₀.1 := by
      by_contra hall
      push Not at hall
      apply hσ_ne
      ext j
      have hsum_eq : ∑ i : Fin D, ((σ i).1 : ℤ) = ∑ i : Fin D, (i.1 : ℤ) :=
        Equiv.sum_comp σ (fun i : Fin D => (i.1 : ℤ))
      by_contra hne
      have hne' : (σ j).1 ≠ j.1 := by simpa using hne
      have hlt_nat : j.1 < (σ j).1 := lt_of_le_of_ne (hall j) hne'.symm
      have hlt_j : (j.1 : ℤ) < ((σ j).1 : ℤ) := by exact_mod_cast hlt_nat
      have hsum_lt : ∑ i : Fin D, (i.1 : ℤ) < ∑ i : Fin D, ((σ i).1 : ℤ) :=
        Finset.sum_lt_sum (fun i _ => by exact_mod_cast hall i) ⟨j, Finset.mem_univ j, hlt_j⟩
      linarith
    obtain ⟨j₀, hj₀⟩ := hex_lt
    have hnot_le : ¬ j₀.1 ≤ (σ j₀).1 := by omega
    have hM_dvd : (ℓ : ℤ) ∣ M₁ (σ j₀) j₀ := by
      simp only [M₁, Matrix.of_apply, hnot_le, ↓reduceDIte]
      exact dvd_mul_of_dvd_left hαZ_dvd _
    exact dvd_mul_of_dvd_right (dvd_trans hM_dvd (Finset.dvd_prod_of_mem (fun j => M₁ (σ j) j) (Finset.mem_univ j₀))) _
  have hsum_dvd : (ℓ : ℤ) ∣ ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin D)),
      (Equiv.Perm.sign σ : ℤ) * ∏ j : Fin D, M₁ (σ j) j := Finset.dvd_sum hother_dvd
  intro hdet_dvd
  apply hid_ndvd
  have hdiff := dvd_sub hdet_dvd hsum_dvd
  simpa [add_sub_cancel_right] using hdiff

/-- **Theorem 4(1)**: Effective subexponential GCD bound on quadratic integer norms
against non-unit Lucas sequences `lucasU P_L Q_L p` when `ℓ ∣ Q_L` and `ℓ ∤ c j`. -/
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
        (P_L.natAbs + Q_L.natAbs) ^ (6 * dirichletBound p (w - 1)) := by
  classical
  have : Fact (Nat.Prime ℓ) := ⟨hℓ⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  set α := quadAlpha P_L Q_L
  set β := quadBeta P_L Q_L
  let sumQR : QuadRing P_L Q_L :=
    ∑ j : Fin w, (c j : QuadRing P_L Q_L) * α ^ (u j) * β ^ (p - u j)
  set g : ℕ := Int.gcd (quadNorm P_L Q_L sumQR) (lucasU P_L Q_L p)
  have hg_norm : (g : ℤ) ∣ quadNorm P_L Q_L sumQR := Int.gcd_dvd_left _ _
  have hg_U : (g : ℤ) ∣ lucasU P_L Q_L p := Int.gcd_dvd_right _ _
  have hg_QR : (g : QuadRing P_L Q_L) ∣ α ^ p - β ^ p := by
    rw [quadAlpha_pow_sub_quadBeta_pow]
    obtain ⟨q, hq⟩ := hg_U
    refine ⟨(q : QuadRing P_L Q_L) * (α - β), ?_⟩
    calc
      (lucasU P_L Q_L p : QuadRing P_L Q_L) * (α - β)
          = ((g : ℤ) * q : ℤ) • (1 : QuadRing P_L Q_L) * (α - β) := by
        rw [hq]; simp [zsmul_eq_mul]
      _ = (g : QuadRing P_L Q_L) * ((q : QuadRing P_L Q_L) * (α - β)) := by
        simp [Int.cast_mul]; ring
  have hcop_QU : IsCoprime Q_L (lucasU P_L Q_L p) := by
    have hmod_U : lucasU P_L Q_L p ≡ P_L ^ (p - 1) [ZMOD Q_L] := by
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
      have h := lucasU_modEq_pow P_L Q_L (p - 1)
      rwa [hp1] at h
    obtain ⟨k, hk⟩ := hmod_U.symm.dvd
    have hUp_eq : lucasU P_L Q_L p = P_L ^ (p - 1) + Q_L * k := by linarith
    have hcop_pow : IsCoprime (P_L ^ (p - 1)) Q_L := hcop_PQ.pow_left
    obtain ⟨x, y, hxy⟩ := hcop_pow
    refine ⟨y - x * k, x, ?_⟩
    rw [hUp_eq]
    linear_combination hxy
  have hcop_Qg : IsCoprime Q_L (g : ℤ) := hcop_QU.of_isCoprime_of_dvd_right hg_U
  have hpow_homog_mod : ∀ {A₁ B₁ A₂ B₂ : ℕ}, A₁ + B₁ = A₂ + B₂ →
      (A₁ : ℤ) ≡ (A₂ : ℤ) [ZMOD p] →
      (g : QuadRing P_L Q_L) ∣ α ^ A₁ * β ^ B₁ - α ^ A₂ * β ^ B₂ := by
    have haux : ∀ {A₁ B₁ A₂ B₂ : ℕ}, A₁ ≤ A₂ → A₁ + B₁ = A₂ + B₂ →
        (A₁ : ℤ) ≡ (A₂ : ℤ) [ZMOD p] →
        (g : QuadRing P_L Q_L) ∣ α ^ A₁ * β ^ B₁ - α ^ A₂ * β ^ B₂ := by
      intro A₁ B₁ A₂ B₂ hle hdeg hmod
      rw [Int.modEq_iff_dvd] at hmod
      have hdvdN : p ∣ A₂ - A₁ := Int.ofNat_dvd.mp (by rw [Nat.cast_sub hle]; exact hmod)
      obtain ⟨k, hk⟩ := hdvdN
      have hA₂ : A₂ = A₁ + p * k := by omega
      have hB₁ : B₁ = B₂ + p * k := by omega
      have hpow_sub : (g : QuadRing P_L Q_L) ∣ (α ^ p) ^ k - (β ^ p) ^ k := by
        have h1 : α ^ p - β ^ p ∣ (α ^ p) ^ k - (β ^ p) ^ k := sub_dvd_pow_sub_pow _ _ k
        exact hg_QR.trans h1
      have hid : α ^ A₁ * β ^ B₁ - α ^ A₂ * β ^ B₂ =
          -(α ^ A₁ * β ^ B₂ * ((α ^ p) ^ k - (β ^ p) ^ k)) := by
        rw [hA₂, hB₁, pow_add, pow_add, pow_mul, pow_mul]
        ring
      rw [hid]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right hpow_sub _)
    intro A₁ B₁ A₂ B₂ hdeg hmod
    rcases le_total A₁ A₂ with hle | hge
    · exact haux hle hdeg hmod
    · rw [← neg_sub (α ^ A₂ * β ^ B₂)]
      exact dvd_neg.mpr (haux hge hdeg.symm hmod.symm)
  -- Dirichlet approximation on shifted exponents
  set d := w - 1
  have hd : 1 ≤ d := by omega
  set B := dirichletBound p d
  have hB_spec := dirichletBound_spec hp.two_le hd
  let j0 : Fin w := ⟨0, by omega⟩
  let exp : Fin w → ℕ := fun j => u j - u j0
  let u_diff : Fin d → ℕ := fun i => u ⟨i.1 + 1, by omega⟩ - u j0
  obtain ⟨D, hD_pos, hD_le, E, hE_le, hE_cong⟩ :=
    exists_simultaneous_mod_approx hp.two_le hd (fun i => (u_diff i : ℤ))
  have hD_lt : D < p := lt_of_le_of_lt hD_le hB_spec.2.2.2
  let e : Fin w → ℤ := fun j => if h : j.1 = 0 then 0 else E ⟨j.1 - 1, by omega⟩
  have hU_ne : (Finset.univ : Finset (Fin w)).Nonempty := ⟨j0, Finset.mem_univ j0⟩
  let m0 : ℤ := (Finset.univ : Finset (Fin w)).inf' hU_ne e
  let m : Fin w → ℕ := fun j => (e j - m0).toNat
  have hm_eq : ∀ j : Fin w, (m j : ℤ) = e j - m0 := fun j =>
    Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.inf'_le e (Finset.mem_univ j)))
  have hm_le : ∀ j : Fin w, m j ≤ 2 * B := by
    intro j
    obtain ⟨j_min, _, hj_min⟩ := Finset.exists_mem_eq_inf' hU_ne e
    have he_abs : ∀ k : Fin w, |e k| ≤ (B : ℤ) := fun k => by
      simp only [e]
      split_ifs
      · simp
      · rw [Int.abs_eq_natAbs]
        exact_mod_cast hE_le _
    have hdiff : e j - m0 ≤ (2 * B : ℤ) := by
      change e j - (Finset.univ : Finset (Fin w)).inf' hU_ne e ≤ (2 * B : ℤ)
      rw [hj_min]
      have h1 := (le_abs_self (e j)).trans (he_abs j)
      have h2 := (neg_le_abs (e j_min)).trans (he_abs j_min)
      linarith
    zify
    rw [hm_eq j]
    exact hdiff
  have hcong : ∀ j : Fin w, ((D : ℤ) * (exp j : ℤ) : ZMod p) = ((m j : ℤ) + m0 : ZMod p) := by
    intro j
    have hme := hm_eq j
    change ((D : ℤ) * (exp j : ℤ) : ZMod p) = ((m j : ℤ) + m0 : ZMod p)
    rw [hme, Int.cast_sub, sub_add_cancel]
    simp only [e]
    split_ifs with hj0
    · have hj_eq : j = j0 := Fin.ext hj0
      simp [exp, hj_eq]
    · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero hj0
      have hexp_eq : exp j = u_diff ⟨j.1 - 1, by omega⟩ := by
        simp only [exp, u_diff]
        congr 2
        ext
        dsimp only
        omega
      rw [hexp_eq]
      have hdvd := hE_cong ⟨j.1 - 1, by omega⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd
      push_cast at hdvd ⊢
      linear_combination hdvd
  have hm_inj : Function.Injective m := by
    intro j₁ j₂ hm_eq12
    have hZ_eq : ((D : ℤ) * (exp j₁ : ℤ) : ZMod p) = ((D : ℤ) * (exp j₂ : ℤ) : ZMod p) := by
      rw [hcong j₁, hcong j₂, hm_eq12]
    have hcop_Dp : Nat.Coprime D p :=
      ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hD_pos hD_lt)).symm
    have hD_unit : IsUnit (D : ZMod p) := (ZMod.isUnit_iff_coprime D p).mpr hcop_Dp
    have hinv := congrArg (fun x => (D : ZMod p)⁻¹ * x) hZ_eq
    have hd1 : (D : ZMod p)⁻¹ * (D : ZMod p) = 1 := ZMod.inv_mul_of_unit _ hD_unit
    have hexp_ZMod : ((exp j₁ : ℕ) : ZMod p) = ((exp j₂ : ℕ) : ZMod p) := by
      push_cast at hinv ⊢
      linear_combination hinv - hd1 * ((exp j₁ : ℕ) : ZMod p) + hd1 * ((exp j₂ : ℕ) : ZMod p)
    have hexp1_lt : exp j₁ < p := lt_of_le_of_lt (Nat.sub_le _ _) (hu_lt j₁)
    have hexp2_lt : exp j₂ < p := lt_of_le_of_lt (Nat.sub_le _ _) (hu_lt j₂)
    have hv := congrArg ZMod.val hexp_ZMod
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hexp1_lt,
      Nat.mod_eq_of_lt hexp2_lt] at hv
    have hu_eq : u j₁ = u j₂ := by
      have hj0_le1 : u j0 ≤ u j₁ := hu_mono.monotone (Nat.zero_le _)
      have hj0_le2 : u j0 ≤ u j₂ := hu_mono.monotone (Nat.zero_le _)
      dsimp only [exp] at hv
      omega
    exact hu_mono.injective hu_eq
  obtain ⟨j_min, _, hj_min_le⟩ := Finset.exists_min_image Finset.univ m hU_ne
  obtain ⟨j_max, _, hj_max_ge⟩ := Finset.exists_max_image Finset.univ m hU_ne
  have hm_min_zero : m j_min = 0 := by
    obtain ⟨j₀, _, hj₀_eq⟩ := Finset.exists_mem_eq_inf' hU_ne e
    have hm0_zero : m j₀ = 0 := by
      have h : (m j₀ : ℤ) = 0 := by rw [hm_eq j₀]; change e j₀ - (Finset.univ).inf' hU_ne e = 0; rw [hj₀_eq, sub_self]
      exact_mod_cast h
    have hle := hj_min_le j₀ (Finset.mem_univ j₀)
    omega
  set K_max : ℕ := m j_max / D
  have hm_div_le : ∀ j : Fin w, m j / D ≤ K_max := fun j =>
    Nat.div_le_div_right (hj_max_ge j (Finset.mem_univ j))
  have hDK_le : D * K_max ≤ 2 * B :=
    (Nat.div_mul_le_self (m j_max) D).trans' (by rw [mul_comm]) |>.trans (hm_le j_max)
  -- Wait: above is D * (m j_max / D) ≤ m j_max ≤ 2 * B
  have hDK_le' : D * K_max ≤ 2 * B := (Nat.mul_div_le (m j_max) D).trans (hm_le j_max)
  -- Homogeneous circulant resultant matrix Mhom over QuadRing P_L Q_L
  let b_hom : Fin D → QuadRing P_L Q_L := fun r =>
    ∑ j : Fin w with m j % D = r.1,
      (c j : QuadRing P_L Q_L) * α ^ (m j / D) * β ^ (K_max - m j / D)
  let Mhom : Matrix (Fin D) (Fin D) (QuadRing P_L Q_L) := Matrix.of fun i j =>
    if h : j.1 ≤ i.1 then β * b_hom ⟨i.1 - j.1, by omega⟩
    else α * b_hom ⟨i.1 + D - j.1, by omega⟩
  -- Relate g to quadNorm (Mhom.det)
  have hcop_Dp : Nat.Coprime D p :=
    ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hD_pos hD_lt)).symm
  let f : ℕ := ((D : ZMod p)⁻¹).val
  have hDf : D * f ≡ 1 [MOD p] := by
    have hD_unit : IsUnit (D : ZMod p) := (ZMod.isUnit_iff_coprime D p).mpr hcop_Dp
    have h1 : (D : ZMod p) * ((D : ZMod p)⁻¹) = 1 := ZMod.mul_inv_of_unit _ hD_unit
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    simpa [f] using h1
  let X : QuadRing P_L Q_L := α ^ f
  let Y : QuadRing P_L Q_L := β ^ f
  let S_hom : QuadRing P_L Q_L :=
    ∑ r : Fin D, b_hom r * X ^ r.1 * Y ^ (D - 1 - r.1)
  have hXY_cong : (g : QuadRing P_L Q_L) ∣ β * X ^ D - α * Y ^ D := by
    have h1 : β * X ^ D - α * Y ^ D = -(α ^ 1 * β ^ (D * f) - α ^ (D * f) * β ^ 1) := by
      simp only [X, Y, ← pow_mul, pow_one]
      rw [mul_comm f D]
      ring
    rw [h1]
    refine dvd_neg.mpr (hpow_homog_mod (by ring) ?_)
    rw [Int.natCast_modEq_iff]
    exact hDf.symm
  -- Matrix adjugate identity for Mhom
  have hadj_cong : ∃ K0 : QuadRing P_L Q_L,
      (g : QuadRing P_L Q_L) ∣ Mhom.det * Y ^ (2 * (D - 1)) - S_hom * K0 :=
    quadRing_hadj_cong hD_pos b_hom hXY_cong
  -- Relate S_hom to Σ_hom
  let m0_mod : ℕ := (m0 % p).toNat
  have hm0_mod : (m0_mod : ℤ) = m0 % p :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hm0_ZMod : (m0_mod : ZMod p) = (m0 : ZMod p) := by
    rw [← ZMod.intCast_mod m0 p, ← hm0_mod]
    simp
  let M_tot : ℕ := D * K_max + (D - 1)
  let T : ℕ := p * (K_max + f * (M_tot + m0_mod) + 1)
  let A_mult : ℕ := u j0 + f * m0_mod
  let B_mult : ℕ := 2 * T + p - K_max - f * M_tot - A_mult + f * D * K_max
  have hdeg_check : K_max + f * M_tot + A_mult ≤ 2 * T + p := by
    have hp1 : 1 ≤ p := hp.one_lt.le
    have hu0_le : u j0 ≤ p := (hu_lt j0).le
    have h1 : f * M_tot + f * m0_mod = f * (M_tot + m0_mod) := by ring
    have hT_ge : K_max + f * (M_tot + m0_mod) + 1 ≤ T :=
      Nat.le_mul_of_pos_left _ hp.pos
    omega
  have hS_to_sum : (g : QuadRing P_L Q_L) ∣
      α ^ A_mult * β ^ B_mult * S_hom - (α * β) ^ T * sumQR := by
    have hS_expand : S_hom = ∑ j : Fin w,
        (c j : QuadRing P_L Q_L) * (α ^ (m j / D) * β ^ (K_max - m j / D) *
          X ^ (m j % D) * Y ^ (D - 1 - m j % D)) := by
      simp only [S_hom, b_hom, Finset.sum_mul]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun j => (⟨m j % D, Nat.mod_lt _ hD_pos⟩ : Fin D))
        (t := (Finset.univ : Finset (Fin D))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun r _ => ?_
      refine Finset.sum_congr (by ext j; simp [Fin.ext_iff]) fun j hj => ?_
      have hmod : m j % D = r.1 := congrArg Fin.val (Finset.mem_filter.mp hj).2
      rw [hmod]
      ring
    rw [hS_expand, Finset.mul_sum]
    have hsum_mul : (α * β) ^ T * sumQR = ∑ j : Fin w,
        (c j : QuadRing P_L Q_L) * (α ^ (u j + T) * β ^ (p - u j + T)) := by
      simp only [sumQR, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, pow_add, pow_add]
      ring
    rw [hsum_mul, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun j _ => ?_
    set q := m j / D
    set r := m j % D
    have hq_le : q ≤ K_max := hm_div_le j
    have hr_lt : r < D := Nat.mod_lt _ hD_pos
    have hq_pow : (g : QuadRing P_L Q_L) ∣ (α * Y ^ D) ^ q - (β * X ^ D) ^ q := by
      have h1 : α * Y ^ D - β * X ^ D ∣ (α * Y ^ D) ^ q - (β * X ^ D) ^ q :=
        sub_dvd_pow_sub_pow _ _ q
      have hbase : (g : QuadRing P_L Q_L) ∣ α * Y ^ D - β * X ^ D := by
        simpa [neg_sub] using dvd_neg.mpr hXY_cong
      exact hbase.trans h1
    have hDq_le : D * q ≤ D * K_max := Nat.mul_le_mul_left D hq_le
    have hm_j : D * q + r = m j := Nat.div_add_mod (m j) D
    have hm_j_le_M : m j ≤ M_tot := by dsimp only [M_tot]; omega
    have hterm1 : α ^ A_mult * β ^ B_mult *
        ((c j : QuadRing P_L Q_L) * (α ^ q * β ^ (K_max - q) * X ^ r * Y ^ (D - 1 - r))) -
        (c j : QuadRing P_L Q_L) * (α ^ (A_mult + f * m j) *
          β ^ (B_mult - f * D * K_max + K_max + f * (M_tot - m j))) =
        (c j : QuadRing P_L Q_L) * (α ^ A_mult * β ^ (B_mult - f * D * K_max + K_max - q) *
          X ^ r * Y ^ (D - 1 - r) * Y ^ (D * (K_max - q))) *
          ((α * Y ^ D) ^ q - (β * X ^ D) ^ q) := by
      have hB_ge : f * D * K_max ≤ B_mult := by omega
      have hK_ge_q : q ≤ K_max := hq_le
      have hDK : D * (K_max - q) + D * q = D * K_max := by
        rw [← mul_add, Nat.sub_add_cancel hq_le]
      have hX_nat : r + D * q = m j := by omega
      have hX : X ^ r * (X ^ D) ^ q = X ^ m j := by
        simp only [X, ← pow_mul, ← pow_add]
        rw [mul_assoc f D q, ← mul_add, hX_nat]
      have hY_nat : (D - 1 - r) + D * (K_max - q) = M_tot - m j := by
        dsimp only [M_tot]
        rw [← hDK, ← hm_j]
        omega
      have hY : Y ^ (D - 1 - r) * Y ^ (D * (K_max - q)) = Y ^ (M_tot - m j) := by
        simp only [Y, ← pow_mul, ← pow_add]
        rw [← mul_add, hY_nat]
      have hB_exp1 : B_mult + (K_max - q) =
          (B_mult - f * D * K_max + K_max - q) + f * D * K_max := by omega
      have hB_exp2 : B_mult - f * D * K_max + K_max + f * (M_tot - m j) =
          (B_mult - f * D * K_max + K_max - q) + q + f * (M_tot - m j) := by omega
      have hY_split : Y ^ (D * K_max) = Y ^ (D * (K_max - q)) * (Y ^ D) ^ q := by
        rw [← hDK, pow_add, pow_mul Y D q]
      have hY_tot : β ^ (f * D * K_max) = Y ^ (D * (K_max - q)) * (Y ^ D) ^ q := by
        rw [← hY_split]
        dsimp only [Y]
        rw [← pow_mul, mul_assoc]
      have hf1 : α ^ A_mult * X ^ m j = α ^ (A_mult + f * m j) := by
        dsimp only [X]
        rw [← pow_mul, ← pow_add]
      have hf2 : β ^ B_mult * β ^ (K_max - q) =
          β ^ (B_mult - f * D * K_max) * (β ^ (f * D * K_max) * β ^ (K_max - q)) := by
        rw [← mul_assoc (β ^ (B_mult - f * D * K_max))]
        rw [← pow_add β (B_mult - f * D * K_max) (f * D * K_max), Nat.sub_add_cancel hB_ge]
      have hf3 : β ^ (B_mult - f * D * K_max + K_max - q) * β ^ q * Y ^ (M_tot - m j) =
          β ^ (B_mult - f * D * K_max + K_max + f * (M_tot - m j)) := by
        dsimp only [Y]
        rw [← pow_mul, ← pow_add, ← pow_add, hB_exp2]
      calc
        α ^ A_mult * β ^ B_mult * ((c j : QuadRing P_L Q_L) * (α ^ q * β ^ (K_max - q) * X ^ r * Y ^ (D - 1 - r))) -
            (c j : QuadRing P_L Q_L) * (α ^ (A_mult + f * m j) *
              β ^ (B_mult - f * D * K_max + K_max + f * (M_tot - m j)))
            = (c j : QuadRing P_L Q_L) * (α ^ A_mult * (β ^ B_mult * β ^ (K_max - q)) * (α ^ q * X ^ r * Y ^ (D - 1 - r))) -
              (c j : QuadRing P_L Q_L) * ((α ^ A_mult * X ^ m j) *
                (β ^ (B_mult - f * D * K_max + K_max - q) * β ^ q * Y ^ (M_tot - m j))) := by
          rw [hf1, hf3]; ring
        _ = (c j : QuadRing P_L Q_L) * (α ^ A_mult *
                (β ^ (B_mult - f * D * K_max) * (β ^ (f * D * K_max) * β ^ (K_max - q))) *
                (α ^ q * X ^ r * Y ^ (D - 1 - r))) -
              (c j : QuadRing P_L Q_L) * ((α ^ A_mult * X ^ m j) *
                (β ^ (B_mult - f * D * K_max + K_max - q) * β ^ q * Y ^ (M_tot - m j))) := by
          rw [hf2]
        _ = (c j : QuadRing P_L Q_L) * (α ^ A_mult * β ^ (B_mult - f * D * K_max + K_max - q) *
              X ^ r * Y ^ (D - 1 - r) * Y ^ (D * (K_max - q))) *
              (α ^ q * (Y ^ D) ^ q - β ^ q * (X ^ D) ^ q) := by
          rw [hY_tot, ← hX, ← hY]
          have hB_eq' : B_mult - f * D * K_max + (K_max - q) = B_mult - f * D * K_max + K_max - q := by omega
          have hB_pow : β ^ (B_mult - f * D * K_max) * β ^ (K_max - q) = β ^ (B_mult - f * D * K_max + K_max - q) := by
            rw [← pow_add, hB_eq']
          calc
            (c j : QuadRing P_L Q_L) * (α ^ A_mult * (β ^ (B_mult - f * D * K_max) *
                  (Y ^ (D * (K_max - q)) * (Y ^ D) ^ q * β ^ (K_max - q))) *
                  (α ^ q * X ^ r * Y ^ (D - 1 - r))) -
                (c j : QuadRing P_L Q_L) * ((α ^ A_mult * (X ^ r * (X ^ D) ^ q)) *
                  (β ^ (B_mult - f * D * K_max + K_max - q) * β ^ q *
                    (Y ^ (D - 1 - r) * Y ^ (D * (K_max - q)))))
                = (c j : QuadRing P_L Q_L) * (α ^ A_mult * (β ^ (B_mult - f * D * K_max) * β ^ (K_max - q)) *
                    Y ^ (D * (K_max - q)) * (Y ^ D) ^ q * α ^ q * X ^ r * Y ^ (D - 1 - r)) -
                  (c j : QuadRing P_L Q_L) * (α ^ A_mult * X ^ r * (X ^ D) ^ q *
                    β ^ (B_mult - f * D * K_max + K_max - q) * β ^ q *
                    Y ^ (D - 1 - r) * Y ^ (D * (K_max - q))) := by ring
            _ = (c j : QuadRing P_L Q_L) * (α ^ A_mult * β ^ (B_mult - f * D * K_max + K_max - q) *
                    Y ^ (D * (K_max - q)) * (Y ^ D) ^ q * α ^ q * X ^ r * Y ^ (D - 1 - r)) -
                  (c j : QuadRing P_L Q_L) * (α ^ A_mult * X ^ r * (X ^ D) ^ q *
                    β ^ (B_mult - f * D * K_max + K_max - q) * β ^ q *
                    Y ^ (D - 1 - r) * Y ^ (D * (K_max - q))) := by rw [hB_pow]
            _ = (c j : QuadRing P_L Q_L) * (α ^ A_mult * β ^ (B_mult - f * D * K_max + K_max - q) *
                  X ^ r * Y ^ (D - 1 - r) * Y ^ (D * (K_max - q))) *
                  (α ^ q * (Y ^ D) ^ q - β ^ q * (X ^ D) ^ q) := by ring
        _ = (c j : QuadRing P_L Q_L) * (α ^ A_mult * β ^ (B_mult - f * D * K_max + K_max - q) *
              X ^ r * Y ^ (D - 1 - r) * Y ^ (D * (K_max - q))) *
              ((α * Y ^ D) ^ q - (β * X ^ D) ^ q) := by
          rw [mul_pow, mul_pow]
    have hdvd1 : (g : QuadRing P_L Q_L) ∣
        α ^ A_mult * β ^ B_mult *
          ((c j : QuadRing P_L Q_L) * (α ^ q * β ^ (K_max - q) * X ^ r * Y ^ (D - 1 - r))) -
          (c j : QuadRing P_L Q_L) * (α ^ (A_mult + f * m j) *
            β ^ (B_mult - f * D * K_max + K_max + f * (M_tot - m j))) := by
      rw [hterm1]
      exact dvd_mul_of_dvd_right hq_pow _
    have hdvd2 : (g : QuadRing P_L Q_L) ∣
        (c j : QuadRing P_L Q_L) * (α ^ (A_mult + f * m j) *
            β ^ (B_mult - f * D * K_max + K_max + f * (M_tot - m j))) -
          (c j : QuadRing P_L Q_L) * (α ^ (u j + T) * β ^ (p - u j + T)) := by
      rw [← mul_sub]
      refine dvd_mul_of_dvd_right (hpow_homog_mod ?_ ?_) _
      · have hu_le : u j ≤ p := (hu_lt j).le
        have hfm_sum : f * m j + f * (M_tot - m j) = f * M_tot := by
          rw [← mul_add, Nat.add_sub_of_le hm_j_le_M]
        have hB_eq : B_mult - f * D * K_max + K_max =
            2 * T + p - K_max - f * M_tot - A_mult + K_max := by
          dsimp only [B_mult]
          omega
        omega
      · rw [← ZMod.intCast_eq_intCast_iff]
        push_cast
        have hT_mod : ((T : ℕ) : ZMod p) = 0 := by
          simp only [T, Nat.cast_mul, ZMod.natCast_self, zero_mul]
        have hD_f : (D : ZMod p) * (f : ZMod p) = 1 := by
          have := hDf
          rw [← ZMod.natCast_eq_natCast_iff] at this
          simpa using this
        have hcong_j : (D : ZMod p) * (exp j : ZMod p) = (m j : ZMod p) + (m0 : ZMod p) := by
          simpa using hcong j
        have hu0_le : u j0 ≤ u j := hu_mono.monotone (Nat.zero_le _)
        have h1 : (A_mult : ZMod p) + (f : ZMod p) * (m j : ZMod p) =
            (u j0 : ZMod p) + (f : ZMod p) * ((m j : ZMod p) + (m0 : ZMod p)) := by
          simp only [A_mult, Nat.cast_add, Nat.cast_mul, hm0_ZMod]
          ring
        rw [h1, ← hcong_j, ← mul_assoc, mul_comm (f : ZMod p) (D : ZMod p), hD_f, one_mul, hT_mod, add_zero]
        have hu_sub : (u j0 : ZMod p) + (exp j : ZMod p) = (u j : ZMod p) := by
          dsimp only [exp]
          have hnat : u j0 + (u j - u j0) = u j := Nat.add_sub_of_le hu0_le
          rw [← Nat.cast_add, hnat]
        rw [hu_sub]
    simpa [sub_add_sub_cancel] using dvd_add hdvd1 hdvd2
  obtain ⟨K0, hK0⟩ := hadj_cong
  have hcombine : (g : QuadRing P_L Q_L) ∣
      (α ^ A_mult * β ^ B_mult * Y ^ (2 * (D - 1))) * Mhom.det - (α * β) ^ T * sumQR * K0 := by
    have h1 := dvd_mul_of_dvd_right hK0 (α ^ A_mult * β ^ B_mult)
    have h2 : (g : QuadRing P_L Q_L) ∣ (α ^ A_mult * β ^ B_mult * S_hom - (α * β) ^ T * sumQR) * K0 :=
      dvd_mul_of_dvd_left hS_to_sum K0
    have hid : (α ^ A_mult * β ^ B_mult * Y ^ (2 * (D - 1))) * Mhom.det - (α * β) ^ T * sumQR * K0 =
        α ^ A_mult * β ^ B_mult * (Mhom.det * Y ^ (2 * (D - 1)) - S_hom * K0) +
          (α ^ A_mult * β ^ B_mult * S_hom - (α * β) ^ T * sumQR) * K0 := by ring
    rw [hid]
    exact dvd_add h1 h2
  have hnorm_dvd : (g : ℤ) ∣
      quadNorm P_L Q_L ((α ^ A_mult * β ^ B_mult * Y ^ (2 * (D - 1))) * Mhom.det) -
        quadNorm P_L Q_L ((α * β) ^ T * sumQR * K0) :=
    quadRing_dvd_norm_sub_norm hcombine
  have hQ_norm_α : quadNorm P_L Q_L α = Q_L := by simp [quadNorm, α, quadAlpha]
  have hQ_norm_β : quadNorm P_L Q_L β = Q_L := by simp [quadNorm, β, quadBeta]; ring
  have hQ_norm_Y : quadNorm P_L Q_L Y = Q_L ^ f := by
    simp only [Y]
    induction f with
    | zero => simp only [pow_zero, quadNorm, QuadRing.fst_one, QuadRing.snd_one]; ring
    | succ k ih => rw [pow_succ, quadNorm_mul, ih, hQ_norm_β, pow_succ]
  have hnorm_pow_α : ∀ k : ℕ, quadNorm P_L Q_L (α ^ k) = Q_L ^ k := fun k => by
    induction k with
    | zero => simp only [pow_zero, quadNorm, QuadRing.fst_one, QuadRing.snd_one]; ring
    | succ k ih => rw [pow_succ, quadNorm_mul, ih, hQ_norm_α, pow_succ]
  have hnorm_pow_β : ∀ k : ℕ, quadNorm P_L Q_L (β ^ k) = Q_L ^ k := fun k => by
    induction k with
    | zero => simp only [pow_zero, quadNorm, QuadRing.fst_one, QuadRing.snd_one]; ring
    | succ k ih => rw [pow_succ, quadNorm_mul, ih, hQ_norm_β, pow_succ]
  have hnorm_rhs_dvd : (g : ℤ) ∣ quadNorm P_L Q_L ((α * β) ^ T * sumQR * K0) := by
    rw [quadNorm_mul, quadNorm_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hg_norm _) _
  have hnorm_lhs_dvd : (g : ℤ) ∣
      Q_L ^ (A_mult + B_mult + f * (2 * (D - 1))) * quadNorm P_L Q_L (Mhom.det) := by
    have h1 : (g : ℤ) ∣ quadNorm P_L Q_L ((α ^ A_mult * β ^ B_mult * Y ^ (2 * (D - 1))) * Mhom.det) := by
      have hadd := dvd_add hnorm_dvd hnorm_rhs_dvd
      rwa [sub_add_cancel] at hadd
    rw [quadNorm_mul, quadNorm_mul, quadNorm_mul, hnorm_pow_α, hnorm_pow_β] at h1
    have hY2 : quadNorm P_L Q_L (Y ^ (2 * (D - 1))) = Q_L ^ (f * (2 * (D - 1))) := by
      simp only [Y, ← pow_mul]
      exact hnorm_pow_β _
    rw [hY2, ← pow_add, ← pow_add] at h1
    exact h1
  have hg_dvd_det_norm : (g : ℤ) ∣ quadNorm P_L Q_L (Mhom.det) :=
    (hcop_Qg.pow_left).symm.dvd_of_dvd_mul_left hnorm_lhs_dvd
  -- Prove quadNorm P_L Q_L (Mhom.det) ≠ 0 via Hensel lift t_N mod ℓ^N
  have hcop_ℓP' : ¬ ((ℓ : ℤ) ∣ P_L) := by
    intro hdvd
    obtain ⟨x, y, hxy⟩ := hcop_PQ
    have : (ℓ : ℤ) ∣ 1 := by
      rw [← hxy]
      exact dvd_add (dvd_mul_of_dvd_right hdvd x) (dvd_mul_of_dvd_right hℓQ y)
    exact hℓ.not_dvd_one (Int.ofNat_dvd.mp this)
  have hQ_nz : Q_L ≠ 0 := by omega
  set v_Q : ℕ := padicValInt ℓ Q_L
  have hvQ_pos : 1 ≤ v_Q := by
    by_contra h0
    have hz : v_Q = 0 := Nat.eq_zero_of_not_pos h0
    rw [padicValInt.eq_zero_iff] at hz
    rcases hz with h1 | h0' | hndvd
    · exact hℓ.ne_one h1
    · exact hQ_nz h0'
    · exact hndvd hℓQ
  set N : ℕ := D * (K_max + 1) * v_Q + 1
  obtain ⟨t_N, htN_dvd, htN_cong⟩ := henselRoot P_L Q_L hℓ hcop_ℓP' hℓQ N
  let α_Z : ℤ := t_N
  let β_Z : ℤ := P_L - t_N
  have hβZ_ndvd : ¬ ((ℓ : ℤ) ∣ β_Z) := by
    intro hdvd
    apply hcop_ℓP'
    have : P_L = β_Z + t_N := by simp [β_Z]
    rw [this]
    exact dvd_add hdvd htN_dvd
  have hβZ_nz : β_Z ≠ 0 := fun h0 => hβZ_ndvd (by rw [h0]; exact dvd_zero _)
  have hβZ_val : padicValInt ℓ β_Z = 0 :=
    padicValInt.eq_zero_iff.mpr (Or.inr (Or.inr hβZ_ndvd))
  have hαβ_cong : (ℓ : ℤ) ^ N ∣ α_Z * β_Z - Q_L := by
    have hid : α_Z * β_Z - Q_L = -(t_N ^ 2 - P_L * t_N + Q_L) := by simp [α_Z, β_Z]; ring
    rw [hid]
    exact dvd_neg.mpr htN_cong
  have hvQ_lt_N : v_Q < N := by
    have h1 : 1 ≤ D * (K_max + 1) := Nat.mul_pos hD_pos (Nat.succ_pos _)
    have h2 : v_Q ≤ D * (K_max + 1) * v_Q := Nat.le_mul_of_pos_left v_Q h1
    exact Nat.lt_succ_of_le h2
  have hαZ_nz : α_Z ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_sub, dvd_neg] at hαβ_cong
    have hle : N ≤ v_Q := (padicValInt_dvd_iff N Q_L).mp hαβ_cong |>.resolve_left hQ_nz
    exact absurd hle (Nat.not_le_of_gt hvQ_lt_N)
  have hαZ_val : padicValInt ℓ α_Z = v_Q := by
    have hprod_val : padicValInt ℓ (α_Z * β_Z) = v_Q := by
      have hdvd_Q : (ℓ : ℤ) ^ v_Q ∣ α_Z * β_Z := by
        have h1 : (ℓ : ℤ) ^ v_Q ∣ (ℓ : ℤ) ^ N := pow_dvd_pow (ℓ : ℤ) hvQ_lt_N.le
        have h2 := h1.trans hαβ_cong
        have h3 : (ℓ : ℤ) ^ v_Q ∣ Q_L := padicValInt_dvd Q_L
        have hadd := dvd_add h2 h3
        rwa [sub_add_cancel] at hadd
      have hndvd_Q : ¬ ((ℓ : ℤ) ^ (v_Q + 1) ∣ α_Z * β_Z) := by
        intro hdvd
        have h1 : (ℓ : ℤ) ^ (v_Q + 1) ∣ (ℓ : ℤ) ^ N := pow_dvd_pow (ℓ : ℤ) hvQ_lt_N
        have h2 := h1.trans hαβ_cong
        have hQ_dvd : (ℓ : ℤ) ^ (v_Q + 1) ∣ Q_L := by
          rw [show Q_L = α_Z * β_Z - (α_Z * β_Z - Q_L) by ring]
          exact dvd_sub hdvd h2
        have hle := ((padicValInt_dvd_iff (v_Q + 1) Q_L).mp hQ_dvd).resolve_left hQ_nz
        omega
      have hnz := mul_ne_zero hαZ_nz hβZ_nz
      have hge : v_Q ≤ padicValInt ℓ (α_Z * β_Z) :=
        ((padicValInt_dvd_iff v_Q (α_Z * β_Z)).mp hdvd_Q).resolve_left hnz
      have hlt : padicValInt ℓ (α_Z * β_Z) < v_Q + 1 := by
        by_contra hcon
        exact hndvd_Q ((padicValInt_dvd_iff (v_Q + 1) (α_Z * β_Z)).mpr (Or.inr (Nat.le_of_not_lt hcon)))
      omega
    rw [padicValInt.mul hαZ_nz hβZ_nz, hβZ_val, add_zero] at hprod_val
    exact hprod_val
  -- Define φ_N : QuadRing →+* ZMod (ℓ^N) and integer lifts M₁, M₂
  let φ_N := quadRingToZMod P_L Q_L (ℓ ^ N) t_N (by exact_mod_cast htN_cong)
  have hφ_α : φ_N α = (α_Z : ZMod (ℓ ^ N)) := by
    simp [φ_N, quadRingToZMod, α, quadAlpha, α_Z]
  have hφ_β : φ_N β = (β_Z : ZMod (ℓ ^ N)) := by
    simp [φ_N, quadRingToZMod, β, quadBeta, β_Z]
    ring
  let b₁ : Fin D → ℤ := fun r =>
    ∑ j : Fin w with m j % D = r.1, c j * α_Z ^ (m j / D) * β_Z ^ (K_max - m j / D)
  let M₁ : Matrix (Fin D) (Fin D) ℤ := Matrix.of fun i j =>
    if h : j.1 ≤ i.1 then β_Z * b₁ ⟨i.1 - j.1, by omega⟩
    else α_Z * b₁ ⟨i.1 + D - j.1, by omega⟩
  let b₂ : Fin D → ℤ := fun r =>
    ∑ j : Fin w with m j % D = r.1, c j * β_Z ^ (m j / D) * α_Z ^ (K_max - m j / D)
  let M₂ : Matrix (Fin D) (Fin D) ℤ := Matrix.of fun i j =>
    if h : j.1 ≤ i.1 then α_Z * b₂ ⟨i.1 - j.1, by omega⟩
    else β_Z * b₂ ⟨i.1 + D - j.1, by omega⟩
  have hM₁_map : (M₁.det : ZMod (ℓ ^ N)) = φ_N Mhom.det := by
    change (Int.castRingHom (ZMod (ℓ ^ N))) M₁.det = φ_N Mhom.det
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    ext i j
    change ((M₁ i j : ℤ) : ZMod (ℓ ^ N)) = φ_N (Mhom i j)
    dsimp only [M₁, Mhom, Matrix.of_apply]
    split_ifs
    · simp only [map_mul, hφ_β, map_sum, b₁, b_hom]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [map_pow, map_intCast, hφ_α, hφ_β]
    · simp only [map_mul, hφ_α, map_sum, b₁, b_hom]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [map_pow, map_intCast, hφ_α, hφ_β]
  have hconj_α : quadConjHom P_L Q_L α = β := quadConjHom_quadAlpha P_L Q_L
  have hconj_β : quadConjHom P_L Q_L β = α := quadConjHom_quadBeta P_L Q_L
  have hM₂_map : (M₂.det : ZMod (ℓ ^ N)) = φ_N (quadConjHom P_L Q_L Mhom.det) := by
    change (Int.castRingHom (ZMod (ℓ ^ N))) M₂.det = _
    rw [RingHom.map_det (Int.castRingHom (ZMod (ℓ ^ N))), RingHom.map_det, RingHom.map_det]
    congr 1
    ext i j
    change ((M₂ i j : ℤ) : ZMod (ℓ ^ N)) = φ_N (quadConjHom P_L Q_L (Mhom i j))
    dsimp only [M₂, Mhom, Matrix.of_apply]
    split_ifs
    · simp only [map_mul, hconj_β, hφ_α, map_sum, b₂, b_hom]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [map_pow, map_intCast, hconj_α, hconj_β, hφ_α, hφ_β]
    · simp only [map_mul, hconj_α, hφ_β, map_sum, b₂, b_hom]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [map_pow, map_intCast, hconj_α, hconj_β, hφ_α, hφ_β]
  have hℓ_int : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  -- Prove ¬ (ℓ ∣ M₁.det)
  have hM₁_ndvd : ¬ ((ℓ : ℤ) ∣ M₁.det) :=
    M₁_det_ndvd hℓ hD_pos c (fun j => (hc j).2.1) m hm_inj j_min hm_min_zero α_Z β_Z htN_dvd hβZ_ndvd
  -- Prove padicValInt ℓ (M₂.det) = (D - r_max.1) * v_Q < N
  let r_max : Fin D := ⟨m j_max % D, Nat.mod_lt _ hD_pos⟩
  let W₂_val : Fin D → ℕ := fun r => D * padicValInt ℓ (b₂ r) + v_Q * (D - r.1)
  set W₂_star : ℕ := (D - r_max.1) * v_Q
  have hb₂_max_ndvd : ¬ ((ℓ : ℤ) ∣ b₂ r_max) := by
    let Smax := (Finset.univ : Finset (Fin w)).filter (fun j => m j % D = r_max.1)
    have hj_max_mem : j_max ∈ Smax := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    let t₂ : Fin w → ℤ := fun j => c j * β_Z ^ (m j / D) * α_Z ^ (K_max - m j / D)
    have hterm_max : ¬ ((ℓ : ℤ) ∣ t₂ j_max) := by
      simp only [t₂, show K_max - m j_max / D = 0 from Nat.sub_self _, pow_zero, mul_one]
      intro hdvd
      rcases hℓ_int.dvd_or_dvd hdvd with h1 | h2
      · exact (hc j_max).2.1 h1
      · exact hβZ_ndvd (hℓ_int.dvd_of_dvd_pow h2)
    have hrest_dvd : (ℓ : ℤ) ∣ ∑ j ∈ Smax.erase j_max, t₂ j := by
      refine Finset.dvd_sum fun j hj => ?_
      have hj_ne : j ≠ j_max := (Finset.mem_erase.mp hj).1
      have hj_mod : m j % D = r_max.1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
      have hm_lt : m j < m j_max := lt_of_le_of_ne (hj_max_ge j (Finset.mem_univ j)) (hm_inj.ne hj_ne)
      have hq_lt : m j / D < K_max := by
        have h1 : D * (m j / D) + r_max.1 = m j := by rw [← hj_mod]; exact Nat.div_add_mod (m j) D
        have h2 : D * K_max + r_max.1 = m j_max := Nat.div_add_mod (m j_max) D
        nlinarith
      have hα_dvd : (ℓ : ℤ) ∣ α_Z ^ (K_max - m j / D) :=
        dvd_trans htN_dvd (dvd_pow_self _ (by omega))
      exact dvd_mul_of_dvd_right hα_dvd _
    have hb_eq : b₂ r_max = t₂ j_max + ∑ j ∈ Smax.erase j_max, t₂ j :=
      (Finset.add_sum_erase Smax t₂ hj_max_mem).symm
    intro hdvd
    apply hterm_max
    rw [show t₂ j_max = b₂ r_max - ∑ j ∈ Smax.erase j_max, t₂ j by rw [hb_eq, add_sub_cancel_right]]
    exact dvd_sub hdvd hrest_dvd
  have hb₂_max_nz : b₂ r_max ≠ 0 := fun h0 => hb₂_max_ndvd (by rw [h0]; exact dvd_zero _)
  have hb₂_max_val : padicValInt ℓ (b₂ r_max) = 0 :=
    padicValInt.eq_zero_iff.mpr (Or.inr (Or.inr hb₂_max_ndvd))
  have hW₂_max_eq : W₂_val r_max = W₂_star := by
    simp only [W₂_val, hb₂_max_val, mul_zero, zero_add, W₂_star, mul_comm]
  have hW₂_lt : ∀ r : Fin D, r ≠ r_max → b₂ r ≠ 0 → W₂_star < W₂_val r := by
    intro r hr_ne hb_nz
    let Sr := (Finset.univ : Finset (Fin w)).filter (fun j => m j % D = r.1)
    have hSr_ne : Sr.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      apply hb_nz
      simp [b₂, Sr, h0]
    let e_v : Fin w → ℕ := fun j => (K_max - m j / D) * v_Q
    obtain ⟨j_r, hjr_mem, hjr_min⟩ := Finset.exists_min_image Sr e_v hSr_ne
    have hjr_mod : m j_r % D = r.1 := (Finset.mem_filter.mp hjr_mem).2
    have hjr_ne : j_r ≠ j_max := by
      intro heq
      apply hr_ne
      ext
      rw [← hjr_mod, heq]
    have hdvd_br : (ℓ : ℤ) ^ (e_v j_r) ∣ b₂ r := by
      refine Finset.dvd_sum fun j hj => ?_
      have hle : e_v j_r ≤ e_v j := hjr_min j hj
      have hα_dvd : (ℓ : ℤ) ^ (e_v j) ∣ α_Z ^ (K_max - m j / D) := by
        dsimp only [e_v]
        rw [mul_comm, pow_mul, ← hαZ_val]
        exact pow_dvd_pow_of_dvd (padicValInt_dvd α_Z) _
      exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow (ℓ : ℤ) hle) hα_dvd) _
    have hval_br : e_v j_r ≤ padicValInt ℓ (b₂ r) :=
      ((padicValInt_dvd_iff (e_v j_r) (b₂ r)).mp hdvd_br).resolve_left hb_nz
    have hm_lt : m j_r < m j_max := lt_of_le_of_ne (hj_max_ge j_r (Finset.mem_univ j_r)) (hm_inj.ne hjr_ne)
    have hDK1 : D * (K_max + 1) = D * K_max + D := by ring
    have hdiv_r : D * (m j_r / D) + r.1 = m j_r := by
      have := Nat.div_add_mod (m j_r) D
      rwa [hjr_mod] at this
    have hdiv_max : D * K_max + r_max.1 = m j_max := Nat.div_add_mod (m j_max) D
    have hid_r : D * e_v j_r + v_Q * (D - r.1) = v_Q * (D * (K_max + 1) - m j_r) := by
      have hq_le := hm_div_le j_r
      have hr_lt := r.isLt
      have hDq_le' : D * (m j_r / D) ≤ D * K_max := Nat.mul_le_mul_left D hq_le
      have h1 : D * (K_max - m j_r / D) + (D - r.1) = D * (K_max + 1) - m j_r := by
        rw [Nat.mul_sub_left_distrib]
        omega
      calc
        D * ((K_max - m j_r / D) * v_Q) + v_Q * (D - r.1)
            = v_Q * (D * (K_max - m j_r / D) + (D - r.1)) := by ring
        _ = v_Q * (D * (K_max + 1) - m j_r) := by rw [h1]
    have hid_max : W₂_star = v_Q * (D * (K_max + 1) - m j_max) := by
      have hrmax_lt := r_max.isLt
      have h1 : D - r_max.1 = D * (K_max + 1) - m j_max := by omega
      calc
        W₂_star = v_Q * (D - r_max.1) := by simp [W₂_star]; ring
        _ = v_Q * (D * (K_max + 1) - m j_max) := by rw [h1]
    have hstrict : W₂_star < D * e_v j_r + v_Q * (D - r.1) := by
      rw [hid_r, hid_max]
      refine Nat.mul_lt_mul_of_pos_left ?_ hvQ_pos
      have hrmax_lt := r_max.isLt
      omega
    have hmono : D * e_v j_r + v_Q * (D - r.1) ≤ W₂_val r := by
      dsimp only [W₂_val]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left D hval_br) (v_Q * (D - r.1))
    exact lt_of_lt_of_le hstrict hmono
  -- Prove ¬ ((ℓ : ℤ) ^ (W₂_star + 1) ∣ M₂.det) and M₂.det ≠ 0
  have hM₂_val_lt : M₂.det ≠ 0 ∧ padicValInt ℓ M₂.det ≤ W₂_star :=
    M₂_padicVal_le_of_unique_max hℓ hD_pos hvQ_pos α_Z β_Z hαZ_nz hαZ_val
      hβZ_nz hβZ_val b₂ r_max hb₂_max_nz hb₂_max_val hW₂_lt
  have hM₁_nz : M₁.det ≠ 0 := fun h0 => hM₁_ndvd (by rw [h0]; exact dvd_zero _)
  have hM₁_val : padicValInt ℓ M₁.det = 0 :=
    padicValInt.eq_zero_iff.mpr (Or.inr (Or.inr hM₁_ndvd))
  have hW₂_star_lt_N : W₂_star < N := by
    have h1 : D - r_max.1 ≤ D := Nat.sub_le _ _
    have h2 : D * v_Q ≤ D * (K_max + 1) * v_Q := by
      have : D ≤ D * (K_max + 1) := Nat.le_mul_of_pos_right D (Nat.succ_pos _)
      exact Nat.mul_le_mul_right v_Q this
    have : W₂_star ≤ D * v_Q := Nat.mul_le_mul_right v_Q h1
    omega
  have hprod_ndvd_N : ¬ ((ℓ : ℤ) ^ N ∣ M₁.det * M₂.det) := by
    intro hdvd
    have hnz := mul_ne_zero hM₁_nz hM₂_val_lt.1
    have hle := ((padicValInt_dvd_iff N (M₁.det * M₂.det)).mp hdvd).resolve_left hnz
    rw [padicValInt.mul hM₁_nz hM₂_val_lt.1, hM₁_val, zero_add] at hle
    omega
  have hnorm_det_nz : quadNorm P_L Q_L (Mhom.det) ≠ 0 := by
    intro h0
    apply hprod_ndvd_N
    have hZMod0 : ((M₁.det * M₂.det : ℤ) : ZMod (ℓ ^ N)) = 0 := by
      rw [Int.cast_mul, hM₁_map, hM₂_map, ← map_mul, mul_quadConjHom, h0, Int.cast_zero, map_zero]
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (M₁.det * M₂.det) (ℓ ^ N)).mp hZMod0
  -- Complex double-embedding bound
  let Δ_R : ℝ := (P_L : ℝ) ^ 2 - 4 * (Q_L : ℝ)
  let Δ : ℂ := (Δ_R : ℂ)
  let s : ℂ := if 0 ≤ Δ_R then ((Real.sqrt Δ_R : ℝ) : ℂ) else ((Real.sqrt (-Δ_R) : ℝ) : ℂ) * Complex.I
  have hs_sq : s ^ 2 = Δ := by
    by_cases hΔ : 0 ≤ Δ_R
    · simp only [s, hΔ, ↓reduceIte]
      have hsq : (Real.sqrt Δ_R) ^ 2 = Δ_R := Real.sq_sqrt hΔ
      rw [show ((Real.sqrt Δ_R : ℝ) : ℂ) ^ 2 = ((Real.sqrt Δ_R ^ 2 : ℝ) : ℂ) by push_cast; ring, hsq]
    · have hΔ' : 0 ≤ -Δ_R := by linarith
      simp only [s, hΔ, ↓reduceIte, mul_pow, Complex.I_sq]
      have hsq : (Real.sqrt (-Δ_R)) ^ 2 = -Δ_R := Real.sq_sqrt hΔ'
      have hsqC : ((Real.sqrt (-Δ_R) : ℝ) : ℂ) ^ 2 = ((-Δ_R : ℝ) : ℂ) := by exact_mod_cast hsq
      rw [hsqC]
      push_cast [Δ]
      ring
  let α_ℂ : ℂ := ((P_L : ℂ) + s) / 2
  let β_ℂ : ℂ := ((P_L : ℂ) - s) / 2
  have hα_ℂ_root : α_ℂ ^ 2 - (P_L : ℂ) * α_ℂ + (Q_L : ℂ) = 0 := by
    rw [show α_ℂ ^ 2 - (P_L : ℂ) * α_ℂ + (Q_L : ℂ) = (s ^ 2 - Δ) / 4 by
      dsimp only [α_ℂ, Δ, Δ_R]; push_cast; ring, hs_sq, sub_self, zero_div]
  have hβ_ℂ_root : β_ℂ ^ 2 - (P_L : ℂ) * β_ℂ + (Q_L : ℂ) = 0 := by
    rw [show β_ℂ ^ 2 - (P_L : ℂ) * β_ℂ + (Q_L : ℂ) = (s ^ 2 - Δ) / 4 by
      dsimp only [β_ℂ, Δ, Δ_R]; push_cast; ring, hs_sq, sub_self, zero_div]
  let ψ₁ := quadRingToComplex P_L Q_L α_ℂ hα_ℂ_root
  let ψ₂ := quadRingToComplex P_L Q_L β_ℂ hβ_ℂ_root
  have hψ_norm : ∀ z : QuadRing P_L Q_L, (quadNorm P_L Q_L z : ℂ) = ψ₁ z * ψ₂ z := by
    intro z
    simp only [ψ₁, ψ₂, quadRingToComplex, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, quadNorm]
    have hsum : α_ℂ + β_ℂ = (P_L : ℂ) := by dsimp only [α_ℂ, β_ℂ]; ring
    have hprod : α_ℂ * β_ℂ = (Q_L : ℂ) := by
      rw [show α_ℂ * β_ℂ = (Q_L : ℂ) + (Δ - s ^ 2) / 4 by
        dsimp only [α_ℂ, β_ℂ, Δ, Δ_R]; push_cast; ring, hs_sq, sub_self, zero_div, add_zero]
    push_cast
    calc
      (z.1 : ℂ) ^ 2 + (P_L : ℂ) * (z.1 : ℂ) * (z.2 : ℂ) + (Q_L : ℂ) * (z.2 : ℂ) ^ 2
          = (z.1 : ℂ) ^ 2 + (α_ℂ + β_ℂ) * (z.1 : ℂ) * (z.2 : ℂ) + (α_ℂ * β_ℂ) * (z.2 : ℂ) ^ 2 := by
        rw [hsum, hprod]
      _ = ((z.1 : ℂ) + (z.2 : ℂ) * α_ℂ) * ((z.1 : ℂ) + (z.2 : ℂ) * β_ℂ) := by ring
  set R0 : ℝ := ((P_L.natAbs + Q_L.natAbs : ℕ) : ℝ)
  have hR0_ge2 : 2 ≤ R0 := by dsimp only [R0]; exact_mod_cast (by omega : 2 ≤ P_L.natAbs + Q_L.natAbs)
  have hα_norm_le : ‖α_ℂ‖ ≤ R0 := complex_quad_root_norm_le P_L Q_L α_ℂ hα_ℂ_root
  have hβ_norm_le : ‖β_ℂ‖ ≤ R0 := complex_quad_root_norm_le P_L Q_L β_ℂ hβ_ℂ_root
  have hψ_bound : ∀ (ψ : QuadRing P_L Q_L →+* ℂ),
      ‖ψ α‖ ≤ R0 → ‖ψ β‖ ≤ R0 →
      ‖ψ (Mhom.det)‖ ≤ (w * H : ℝ) ^ D * R0 ^ (D * (K_max + 1)) :=
    fun ψ hψα hψβ => complex_Mhom_det_norm_le hD_pos c (fun k => (hc k).2.2) m hm_div_le
      R0 (by linarith) ψ hψα hψβ
  have hψ₁α : ‖ψ₁ α‖ ≤ R0 := by
    simpa [ψ₁, quadRingToComplex, α, quadAlpha] using hα_norm_le
  have hψ₁β : ‖ψ₁ β‖ ≤ R0 := by
    have h1 : ψ₁ β = α_ℂ * 0 + β_ℂ := by
      have h := congrArg ψ₁ (quadAlpha_add_quadBeta P_L Q_L)
      simp only [map_add, map_intCast] at h
      have hα1 : ψ₁ α = α_ℂ := by simp [ψ₁, quadRingToComplex, α, quadAlpha]
      linear_combination h - hα1
    simpa [h1] using hβ_norm_le
  have hψ₂α : ‖ψ₂ α‖ ≤ R0 := by
    simpa [ψ₂, quadRingToComplex, α, quadAlpha] using hβ_norm_le
  have hψ₂β : ‖ψ₂ β‖ ≤ R0 := by
    have h1 : ψ₂ β = α_ℂ := by
      have h := congrArg ψ₂ (quadAlpha_add_quadBeta P_L Q_L)
      simp only [map_add, map_intCast] at h
      have hα2 : ψ₂ α = β_ℂ := by simp [ψ₂, quadRingToComplex, α, quadAlpha]
      dsimp only [α_ℂ, β_ℂ] at h hα2 ⊢
      linear_combination h - hα2
    simpa [h1] using hα_norm_le
  have hb₁ := hψ_bound ψ₁ hψ₁α hψ₁β
  have hb₂ := hψ_bound ψ₂ hψ₂α hψ₂β
  have hnorm_real_le : ((quadNorm P_L Q_L Mhom.det).natAbs : ℝ) ≤
      ((w * H) ^ (2 * B) * (P_L.natAbs + Q_L.natAbs) ^ (6 * B) : ℕ) := by
    have hnat : ((quadNorm P_L Q_L Mhom.det).natAbs : ℝ) = ‖(quadNorm P_L Q_L Mhom.det : ℂ)‖ := by
      rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hnat, hψ_norm Mhom.det, norm_mul]
    have hprod_le : ‖ψ₁ Mhom.det‖ * ‖ψ₂ Mhom.det‖ ≤
        ((w * H : ℝ) ^ D * R0 ^ (D * (K_max + 1))) * ((w * H : ℝ) ^ D * R0 ^ (D * (K_max + 1))) :=
      mul_le_mul hb₁ hb₂ (norm_nonneg _) (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg (by linarith) _))
    refine hprod_le.trans ?_
    have hexp1 : 2 * D ≤ 2 * B := Nat.mul_le_mul_left 2 hD_le
    have hexp2 : 2 * (D * (K_max + 1)) ≤ 6 * B := by
      calc 2 * (D * (K_max + 1)) = 2 * (D * K_max + D) := by ring
        _ ≤ 2 * (2 * B + B) := Nat.mul_le_mul_left 2 (Nat.add_le_add hDK_le hD_le)
        _ = 6 * B := by ring
    have hwH_ge1 : (1 : ℝ) ≤ (w * H : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.lt_of_lt_of_le (by decide) hw) hH
    have hR0_ge1 : (1 : ℝ) ≤ R0 := le_trans (by norm_num) hR0_ge2
    calc
      ((w * H : ℝ) ^ D * R0 ^ (D * (K_max + 1))) * ((w * H : ℝ) ^ D * R0 ^ (D * (K_max + 1)))
          = (w * H : ℝ) ^ (2 * D) * R0 ^ (2 * (D * (K_max + 1))) := by
        rw [two_mul D, two_mul (D * (K_max + 1)), pow_add, pow_add]; ring
      _ ≤ (w * H : ℝ) ^ (2 * B) * R0 ^ (6 * B) :=
        mul_le_mul (pow_le_pow_right₀ hwH_ge1 hexp1) (pow_le_pow_right₀ hR0_ge1 hexp2)
          (pow_nonneg (le_trans zero_le_one hR0_ge1) _) (pow_nonneg (le_trans zero_le_one hwH_ge1) _)
      _ = (((w * H) ^ (2 * B) * (P_L.natAbs + Q_L.natAbs) ^ (6 * B) : ℕ) : ℝ) := by
        push_cast [R0]
        rfl
  have hg_le_norm : g ≤ (quadNorm P_L Q_L Mhom.det).natAbs := by
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hnorm_det_nz) (Int.ofNat_dvd_left.mp hg_dvd_det_norm)
  exact hg_le_norm.trans (by exact_mod_cast hnorm_real_le)

/-! ### Theorem 4(2): Unit Torus Exponential Breakdown at `P_L = 7, Q_L = 1` -/

/-- Ring homomorphism `ℤ[α, β] →+* ℝ` for `P_L = 7, Q_L = 1`, mapping `quadAlpha 7 1 ↦ φ^4`. -/
noncomputable def quadEmbed71 : QuadRing 7 1 →+* ℝ where
  toFun z := (z.1 : ℝ) + (z.2 : ℝ) * (Real.goldenRatio ^ 4)
  map_one' := by simp [QuadRing.fst_one, QuadRing.snd_one]
  map_mul' z w := by
    have hφ : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
    have hφ4 : (Real.goldenRatio ^ 4) ^ 2 - 7 * (Real.goldenRatio ^ 4) + 1 = 0 := by
      have h4 : Real.goldenRatio ^ 4 = 3 * Real.goldenRatio + 2 := by
        calc
          Real.goldenRatio ^ 4 = (Real.goldenRatio ^ 2) ^ 2 := by ring
          _ = (Real.goldenRatio + 1) ^ 2 := by rw [hφ]
          _ = Real.goldenRatio ^ 2 + 2 * Real.goldenRatio + 1 := by ring
          _ = 3 * Real.goldenRatio + 2 := by rw [hφ]; ring
      rw [h4]
      linear_combination 9 * hφ
    simp only [QuadRing.fst_mul, QuadRing.snd_mul]
    push_cast
    linear_combination -((z.2 : ℝ) * (w.2 : ℝ)) * hφ4
  map_zero' := by simp [QuadRing.fst_zero, QuadRing.snd_zero]
  map_add' z w := by
    simp only [QuadRing.fst_add, QuadRing.snd_add]
    push_cast
    ring

private noncomputable def quadEmbed71Conj : QuadRing 7 1 →+* ℝ where
  toFun z := (z.1 : ℝ) + (z.2 : ℝ) * (Real.goldenConj ^ 4)
  map_one' := by simp [QuadRing.fst_one, QuadRing.snd_one]
  map_mul' z w := by
    have hψ : Real.goldenConj ^ 2 = Real.goldenConj + 1 := Real.goldenConj_sq
    have hψ4 : (Real.goldenConj ^ 4) ^ 2 - 7 * (Real.goldenConj ^ 4) + 1 = 0 := by
      have h4 : Real.goldenConj ^ 4 = 3 * Real.goldenConj + 2 := by
        calc
          Real.goldenConj ^ 4 = (Real.goldenConj ^ 2) ^ 2 := by ring
          _ = (Real.goldenConj + 1) ^ 2 := by rw [hψ]
          _ = Real.goldenConj ^ 2 + 2 * Real.goldenConj + 1 := by ring
          _ = 3 * Real.goldenConj + 2 := by rw [hψ]; ring
      rw [h4]
      linear_combination 9 * hψ
    simp only [QuadRing.fst_mul, QuadRing.snd_mul]
    push_cast
    linear_combination -((z.2 : ℝ) * (w.2 : ℝ)) * hψ4
  map_zero' := by simp [QuadRing.fst_zero, QuadRing.snd_zero]
  map_add' z w := by
    simp only [QuadRing.fst_add, QuadRing.snd_add]
    push_cast
    ring

private lemma quadEmbed71_inj {z w : QuadRing 7 1}
    (h1 : quadEmbed71 z = quadEmbed71 w) (h2 : quadEmbed71Conj z = quadEmbed71Conj w) :
    z = w := by
  have hdiff : Real.goldenRatio ^ 4 ≠ Real.goldenConj ^ 4 := by
    have hφ : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
    have hψ : Real.goldenConj ^ 2 = Real.goldenConj + 1 := Real.goldenConj_sq
    have h4φ : Real.goldenRatio ^ 4 = 3 * Real.goldenRatio + 2 := by
      calc Real.goldenRatio ^ 4 = (Real.goldenRatio + 1) ^ 2 := by rw [← hφ]; ring
      _ = Real.goldenRatio ^ 2 + 2 * Real.goldenRatio + 1 := by ring
      _ = 3 * Real.goldenRatio + 2 := by rw [hφ]; ring
    have h4ψ : Real.goldenConj ^ 4 = 3 * Real.goldenConj + 2 := by
      calc Real.goldenConj ^ 4 = (Real.goldenConj + 1) ^ 2 := by rw [← hψ]; ring
      _ = Real.goldenConj ^ 2 + 2 * Real.goldenConj + 1 := by ring
      _ = 3 * Real.goldenConj + 2 := by rw [hψ]; ring
    rw [h4φ, h4ψ]
    intro heq
    have : Real.goldenRatio - Real.goldenConj = 0 := by linarith
    rw [Real.goldenRatio_sub_goldenConj] at this
    have h5 : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  simp only [quadEmbed71, quadEmbed71Conj, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at h1 h2
  have hyR : (z.2 : ℝ) = (w.2 : ℝ) := by
    have hsub : ((z.2 : ℝ) - (w.2 : ℝ)) * (Real.goldenRatio ^ 4 - Real.goldenConj ^ 4) = 0 := by
      linarith
    rcases mul_eq_zero.mp hsub with hy | h4
    · linarith
    · exact absurd (sub_eq_zero.mp h4) hdiff
  have hxR : (z.1 : ℝ) = (w.1 : ℝ) := by
    rw [hyR] at h1
    linarith
  ext
  · exact_mod_cast hxR
  · exact_mod_cast hyR

private lemma fib_mod_three_period (n : ℕ) : Nat.fib (n + 8) % 3 = Nat.fib n % 3 := by
  have h1 : ∀ k, Nat.fib (k + 2) % 3 = (Nat.fib k % 3 + Nat.fib (k + 1) % 3) % 3 := fun k => by
    rw [Nat.fib_add_two, Nat.add_mod]
  -- Direct expansion of 8 steps modulo 3
  have step : ∀ a b, (a + b) % 3 = ((a % 3) + (b % 3)) % 3 := fun a b => Nat.add_mod a b 3
  have h8 : Nat.fib (n + 8) = 21 * Nat.fib (n + 1) + 13 * Nat.fib n := by
    have f2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    have f3 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
    have f4 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
    have f5 : Nat.fib (n + 5) = Nat.fib (n + 3) + Nat.fib (n + 4) := Nat.fib_add_two
    have f6 : Nat.fib (n + 6) = Nat.fib (n + 4) + Nat.fib (n + 5) := Nat.fib_add_two
    have f7 : Nat.fib (n + 7) = Nat.fib (n + 5) + Nat.fib (n + 6) := Nat.fib_add_two
    have f8 : Nat.fib (n + 8) = Nat.fib (n + 6) + Nat.fib (n + 7) := Nat.fib_add_two
    omega
  rw [h8, Nat.add_mod, Nat.mul_mod, show 21 % 3 = 0 by norm_num, zero_mul, Nat.zero_mod,
    zero_add, Nat.mul_mod, show 13 % 3 = 1 by norm_num, one_mul, Nat.mod_mod, Nat.mod_mod]

private lemma fib_lucas_div_three_of_odd {p : ℕ} (hp_odd : p % 2 = 1) :
    3 ∣ Nat.fib (2 * p + 1) + Nat.fib (2 * p - 1) := by
  have hper : ∀ m : ℕ, 1 ≤ m → (Nat.fib (m + 8 + 1) + Nat.fib (m + 8 - 1)) % 3 =
      (Nat.fib (m + 1) + Nat.fib (m - 1)) % 3 := fun m hm => by
    have hm1 : m + 8 - 1 = (m - 1) + 8 := by omega
    have hm2 : m + 8 + 1 = (m + 1) + 8 := by omega
    rw [hm1, hm2, Nat.add_mod, fib_mod_three_period, fib_mod_three_period, ← Nat.add_mod]
  have hred : ∀ n : ℕ, 2 ≤ n → (n % 8 = 2 ∨ n % 8 = 6) →
      (Nat.fib (n + 1) + Nat.fib (n - 1)) % 3 = 0 := by
    intro n hn hmod
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases lt_or_ge n 8 with hlt | hge
      · have h26 : n = 2 ∨ n = 6 := by omega
        rcases h26 with rfl | rfl <;> decide
      · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hge
        have hm2 : 2 ≤ m := by omega
        have hm_mod : m % 8 = 2 ∨ m % 8 = 6 := by omega
        rw [hm, hper m (by omega), ih m (by omega) hm2 hm_mod]
  have h2p_ge2 : 2 ≤ 2 * p := by omega
  have h2p_mod8 : (2 * p) % 8 = 2 ∨ (2 * p) % 8 = 6 := by omega
  rw [Nat.dvd_iff_mod_eq_zero]
  exact hred (2 * p) h2p_ge2 h2p_mod8

private lemma quad_unit_exp_mod1 (m p : ℕ) (hm : 3 ≤ m) (hp : 4 * m + 1 = p) :
    4 * (p - 2 * m) = 8 * m + 4 ∧
    4 * (p - 2 * (m + 1)) = 8 * m - 4 ∧
    4 * (2 * (3 * m) - p) = 8 * m - 4 ∧
    4 * (2 * (3 * m + 1) - p) = 8 * m + 4 ∧
    8 * m - 4 + 8 = 8 * m + 4 ∧
    8 * m - 4 + 6 = 2 * p := by
  subst hp
  refine ⟨?_, ?_, ?_, ?_, by omega, by omega⟩ <;> omega

private lemma quad_unit_exp_mod3 (m p : ℕ) (hm : 1 ≤ m) (hp : 4 * m + 3 = p) :
    4 * (p - 2 * m) = 8 * m + 12 ∧
    4 * (p - 2 * (m + 1)) = 8 * m + 4 ∧
    4 * (2 * (3 * m + 2) - p) = 8 * m + 4 ∧
    4 * (2 * (3 * m + 3) - p) = 8 * m + 12 ∧
    8 * m + 4 + 8 = 8 * m + 12 ∧
    8 * m + 4 + 2 = 2 * p := by
  subst hp
  refine ⟨?_, ?_, ?_, ?_, by omega, by omega⟩ <;> omega

private lemma quadEmbed71_sum4 (p : ℕ) (u : Fin 4 → ℕ) (c : Fin 4 → ℤ) :
    quadEmbed71 (∑ j : Fin 4, (c j : QuadRing 7 1) * quadAlpha 7 1 ^ (u j) * quadBeta 7 1 ^ (p - u j)) =
      (c 0 : ℝ) * (quadEmbed71 (quadAlpha 7 1) ^ (u 0) * quadEmbed71 (quadBeta 7 1) ^ (p - u 0)) +
      (c 1 : ℝ) * (quadEmbed71 (quadAlpha 7 1) ^ (u 1) * quadEmbed71 (quadBeta 7 1) ^ (p - u 1)) +
      (c 2 : ℝ) * (quadEmbed71 (quadAlpha 7 1) ^ (u 2) * quadEmbed71 (quadBeta 7 1) ^ (p - u 2)) +
      (c 3 : ℝ) * (quadEmbed71 (quadAlpha 7 1) ^ (u 3) * quadEmbed71 (quadBeta 7 1) ^ (p - u 3)) := by
  rw [Fin.sum_univ_four]
  simp only [map_add, map_mul, map_pow, map_intCast]
  ring

private lemma quadEmbed71Conj_sum4 (p : ℕ) (u : Fin 4 → ℕ) (c : Fin 4 → ℤ) :
    quadEmbed71Conj (∑ j : Fin 4, (c j : QuadRing 7 1) * quadAlpha 7 1 ^ (u j) * quadBeta 7 1 ^ (p - u j)) =
      (c 0 : ℝ) * (quadEmbed71Conj (quadAlpha 7 1) ^ (u 0) * quadEmbed71Conj (quadBeta 7 1) ^ (p - u 0)) +
      (c 1 : ℝ) * (quadEmbed71Conj (quadAlpha 7 1) ^ (u 1) * quadEmbed71Conj (quadBeta 7 1) ^ (p - u 1)) +
      (c 2 : ℝ) * (quadEmbed71Conj (quadAlpha 7 1) ^ (u 2) * quadEmbed71Conj (quadBeta 7 1) ^ (p - u 2)) +
      (c 3 : ℝ) * (quadEmbed71Conj (quadAlpha 7 1) ^ (u 3) * quadEmbed71Conj (quadBeta 7 1) ^ (p - u 3)) := by
  rw [Fin.sum_univ_four]
  simp only [map_add, map_mul, map_pow, map_intCast]
  ring

private lemma strictMono_fin4 {a0 a1 a2 a3 : ℕ}
    (h01 : a0 < a1) (h12 : a1 < a2) (h23 : a2 < a3) :
    StrictMono (fun i : Fin 4 =>
      if i.1 = 0 then a0 else if i.1 = 1 then a1 else if i.1 = 2 then a2 else a3) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hij' : i < j := hij
  interval_cases i <;> interval_cases j <;> dsimp only <;> norm_num <;> omega

private lemma quad_unit_bounds_mod1 (m p : ℕ) (hm : 3 ≤ m) (hp : 4 * m + 1 = p) :
    (m < m + 1 ∧ m + 1 < 3 * m ∧ 3 * m < 3 * m + 1) ∧
    (m < p ∧ m + 1 < p ∧ 3 * m < p ∧ 3 * m + 1 < p) ∧
    (2 * (3 * m) ≥ p ∧ 2 * (3 * m + 1) ≥ p ∧ ¬ p ≤ 2 * m ∧ ¬ p ≤ 2 * (m + 1)) := by
  omega

private lemma quad_unit_bounds_mod3 (m p : ℕ) (hm : 1 ≤ m) (hp : 4 * m + 3 = p) :
    (m < m + 1 ∧ m + 1 < 3 * m + 2 ∧ 3 * m + 2 < 3 * m + 3) ∧
    (m < p ∧ m + 1 < p ∧ 3 * m + 2 < p ∧ 3 * m + 3 < p) ∧
    (2 * (3 * m + 2) ≥ p ∧ 2 * (3 * m + 3) ≥ p ∧ ¬ p ≤ 2 * m ∧ ¬ p ≤ 2 * (m + 1)) := by
  omega

private lemma golden_comb_mod1 (m p : ℕ) (hm : 3 ≤ m) (hp : 4 * m + 1 = p) :
    8 * Real.goldenRatio ^ (8 * m + 4) + Real.goldenRatio ^ (8 * m - 4) =
      21 * Real.goldenRatio ^ (2 * p) ∧
    8 * Real.goldenConj ^ (8 * m + 4) + Real.goldenConj ^ (8 * m - 4) =
      21 * Real.goldenConj ^ (2 * p) := by
  have hbase_m : 8 * m - 4 + 8 = 8 * m + 4 := by omega
  have hbase_m2 : 8 * m - 4 + 6 = 2 * p := by omega
  have hφ : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hψ : Real.goldenConj ^ 2 = Real.goldenConj + 1 := Real.goldenConj_sq
  have h8_φ6 : 8 * Real.goldenRatio ^ 8 + 1 = 21 * Real.goldenRatio ^ 6 := by
    have h4 : Real.goldenRatio ^ 4 = 3 * Real.goldenRatio + 2 := by
      calc Real.goldenRatio ^ 4 = (Real.goldenRatio ^ 2) ^ 2 := by ring
        _ = (Real.goldenRatio + 1) ^ 2 := by rw [hφ]
        _ = Real.goldenRatio ^ 2 + 2 * Real.goldenRatio + 1 := by ring
        _ = 3 * Real.goldenRatio + 2 := by rw [hφ]; ring
    have h6 : Real.goldenRatio ^ 6 = 8 * Real.goldenRatio + 5 := by
      calc Real.goldenRatio ^ 6 = Real.goldenRatio ^ 4 * Real.goldenRatio ^ 2 := by ring
        _ = (3 * Real.goldenRatio + 2) * (Real.goldenRatio + 1) := by rw [h4, hφ]
        _ = 3 * Real.goldenRatio ^ 2 + 5 * Real.goldenRatio + 2 := by ring
        _ = 8 * Real.goldenRatio + 5 := by rw [hφ]; ring
    have h8 : Real.goldenRatio ^ 8 = 21 * Real.goldenRatio + 13 := by
      calc Real.goldenRatio ^ 8 = (Real.goldenRatio ^ 4) ^ 2 := by ring
        _ = 9 * Real.goldenRatio ^ 2 + 12 * Real.goldenRatio + 4 := by rw [h4]; ring
        _ = 21 * Real.goldenRatio + 13 := by rw [hφ]; ring
    rw [h8, h6]; ring
  have h8_ψ6 : 8 * Real.goldenConj ^ 8 + 1 = 21 * Real.goldenConj ^ 6 := by
    have h4 : Real.goldenConj ^ 4 = 3 * Real.goldenConj + 2 := by
      calc Real.goldenConj ^ 4 = (Real.goldenConj ^ 2) ^ 2 := by ring
        _ = (Real.goldenConj + 1) ^ 2 := by rw [hψ]
        _ = Real.goldenConj ^ 2 + 2 * Real.goldenConj + 1 := by ring
        _ = 3 * Real.goldenConj + 2 := by rw [hψ]; ring
    have h6 : Real.goldenConj ^ 6 = 8 * Real.goldenConj + 5 := by
      calc Real.goldenConj ^ 6 = Real.goldenConj ^ 4 * Real.goldenConj ^ 2 := by ring
        _ = (3 * Real.goldenConj + 2) * (Real.goldenConj + 1) := by rw [h4, hψ]
        _ = 3 * Real.goldenConj ^ 2 + 5 * Real.goldenConj + 2 := by ring
        _ = 8 * Real.goldenConj + 5 := by rw [hψ]; ring
    have h8 : Real.goldenConj ^ 8 = 21 * Real.goldenConj + 13 := by
      calc Real.goldenConj ^ 8 = (Real.goldenConj ^ 4) ^ 2 := by ring
        _ = 9 * Real.goldenConj ^ 2 + 12 * Real.goldenConj + 4 := by rw [h4]; ring
        _ = 21 * Real.goldenConj + 13 := by rw [hψ]; ring
    rw [h8, h6]; ring
  constructor
  · calc
      8 * Real.goldenRatio ^ (8 * m + 4) + Real.goldenRatio ^ (8 * m - 4)
          = 8 * (Real.goldenRatio ^ (8 * m - 4) * Real.goldenRatio ^ 8) +
              Real.goldenRatio ^ (8 * m - 4) := by rw [← pow_add, hbase_m]
      _ = Real.goldenRatio ^ (8 * m - 4) * (8 * Real.goldenRatio ^ 8 + 1) := by ring
      _ = Real.goldenRatio ^ (8 * m - 4) * (21 * Real.goldenRatio ^ 6) := by rw [h8_φ6]
      _ = 21 * Real.goldenRatio ^ (8 * m - 4 + 6) := by rw [pow_add]; ring
      _ = 21 * Real.goldenRatio ^ (2 * p) := by rw [hbase_m2]
  · calc
      8 * Real.goldenConj ^ (8 * m + 4) + Real.goldenConj ^ (8 * m - 4)
          = 8 * (Real.goldenConj ^ (8 * m - 4) * Real.goldenConj ^ 8) +
              Real.goldenConj ^ (8 * m - 4) := by rw [← pow_add, hbase_m]
      _ = Real.goldenConj ^ (8 * m - 4) * (8 * Real.goldenConj ^ 8 + 1) := by ring
      _ = Real.goldenConj ^ (8 * m - 4) * (21 * Real.goldenConj ^ 6) := by rw [h8_ψ6]
      _ = 21 * Real.goldenConj ^ (8 * m - 4 + 6) := by rw [pow_add]; ring
      _ = 21 * Real.goldenConj ^ (2 * p) := by rw [hbase_m2]

private lemma golden_comb_mod3 (m p : ℕ) (_hm : 1 ≤ m) (hp : 4 * m + 3 = p) :
    Real.goldenRatio ^ (8 * m + 12) + 8 * Real.goldenRatio ^ (8 * m + 4) =
      21 * Real.goldenRatio ^ (2 * p) ∧
    Real.goldenConj ^ (8 * m + 12) + 8 * Real.goldenConj ^ (8 * m + 4) =
      21 * Real.goldenConj ^ (2 * p) := by
  have hbase_m : 8 * m + 4 + 8 = 8 * m + 12 := by omega
  have hbase_m2 : 8 * m + 4 + 2 = 2 * p := by omega
  have hφ : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hψ : Real.goldenConj ^ 2 = Real.goldenConj + 1 := Real.goldenConj_sq
  have h8_φ2 : Real.goldenRatio ^ 8 + 8 = 21 * Real.goldenRatio ^ 2 := by
    have h4 : Real.goldenRatio ^ 4 = 3 * Real.goldenRatio + 2 := by
      calc Real.goldenRatio ^ 4 = (Real.goldenRatio ^ 2) ^ 2 := by ring
        _ = (Real.goldenRatio + 1) ^ 2 := by rw [hφ]
        _ = Real.goldenRatio ^ 2 + 2 * Real.goldenRatio + 1 := by ring
        _ = 3 * Real.goldenRatio + 2 := by rw [hφ]; ring
    have h8 : Real.goldenRatio ^ 8 = 21 * Real.goldenRatio + 13 := by
      calc Real.goldenRatio ^ 8 = (Real.goldenRatio ^ 4) ^ 2 := by ring
        _ = 9 * Real.goldenRatio ^ 2 + 12 * Real.goldenRatio + 4 := by rw [h4]; ring
        _ = 21 * Real.goldenRatio + 13 := by rw [hφ]; ring
    rw [h8, hφ]; ring
  have h8_ψ2 : Real.goldenConj ^ 8 + 8 = 21 * Real.goldenConj ^ 2 := by
    have h4 : Real.goldenConj ^ 4 = 3 * Real.goldenConj + 2 := by
      calc Real.goldenConj ^ 4 = (Real.goldenConj ^ 2) ^ 2 := by ring
        _ = (Real.goldenConj + 1) ^ 2 := by rw [hψ]
        _ = Real.goldenConj ^ 2 + 2 * Real.goldenConj + 1 := by ring
        _ = 3 * Real.goldenConj + 2 := by rw [hψ]; ring
    have h8 : Real.goldenConj ^ 8 = 21 * Real.goldenConj + 13 := by
      calc Real.goldenConj ^ 8 = (Real.goldenConj ^ 4) ^ 2 := by ring
        _ = 9 * Real.goldenConj ^ 2 + 12 * Real.goldenConj + 4 := by rw [h4]; ring
        _ = 21 * Real.goldenConj + 13 := by rw [hψ]; ring
    rw [h8, hψ]; ring
  constructor
  · calc
      Real.goldenRatio ^ (8 * m + 12) + 8 * Real.goldenRatio ^ (8 * m + 4)
          = Real.goldenRatio ^ (8 * m + 4) * Real.goldenRatio ^ 8 +
              8 * Real.goldenRatio ^ (8 * m + 4) := by rw [← pow_add, hbase_m]
      _ = Real.goldenRatio ^ (8 * m + 4) * (Real.goldenRatio ^ 8 + 8) := by ring
      _ = Real.goldenRatio ^ (8 * m + 4) * (21 * Real.goldenRatio ^ 2) := by rw [h8_φ2]
      _ = 21 * Real.goldenRatio ^ (8 * m + 4 + 2) := by rw [pow_add]; ring
      _ = 21 * Real.goldenRatio ^ (2 * p) := by rw [hbase_m2]
  · calc
      Real.goldenConj ^ (8 * m + 12) + 8 * Real.goldenConj ^ (8 * m + 4)
          = Real.goldenConj ^ (8 * m + 4) * Real.goldenConj ^ 8 +
              8 * Real.goldenConj ^ (8 * m + 4) := by rw [← pow_add, hbase_m]
      _ = Real.goldenConj ^ (8 * m + 4) * (Real.goldenConj ^ 8 + 8) := by ring
      _ = Real.goldenConj ^ (8 * m + 4) * (21 * Real.goldenConj ^ 2) := by rw [h8_ψ2]
      _ = 21 * Real.goldenConj ^ (8 * m + 4 + 2) := by rw [pow_add]; ring
      _ = 21 * Real.goldenConj ^ (2 * p) := by rw [hbase_m2]

private lemma forall_fin4_lt {a0 a1 a2 a3 p : ℕ}
    (h0 : a0 < p) (h1 : a1 < p) (h2 : a2 < p) (h3 : a3 < p) :
    ∀ j : Fin 4, (if j.1 = 0 then a0 else if j.1 = 1 then a1 else if j.1 = 2 then a2 else a3) < p := by
  intro ⟨j, hj⟩
  interval_cases j <;> simp only [↓reduceIte] <;> assumption

private lemma forall_fin4_coeff {c0 c1 c2 c3 : ℤ}
    (h0 : c0 ≠ 0 ∧ c0.natAbs ≤ 8) (h1 : c1 ≠ 0 ∧ c1.natAbs ≤ 8)
    (h2 : c2 ≠ 0 ∧ c2.natAbs ≤ 8) (h3 : c3 ≠ 0 ∧ c3.natAbs ≤ 8) :
    ∀ j : Fin 4, (fun i : Fin 4 => if i.1 = 0 then c0 else if i.1 = 1 then c1 else if i.1 = 2 then c2 else c3) j ≠ 0 ∧
      ((fun i : Fin 4 => if i.1 = 0 then c0 else if i.1 = 1 then c1 else if i.1 = 2 then c2 else c3) j).natAbs ≤ 8 := by
  intro ⟨j, hj⟩
  interval_cases j <;> simp only [↓reduceIte] <;> assumption

private lemma quad_unit_coeffs_mod1 :
    ∀ j : Fin 4, (fun i : Fin 4 => if i.1 = 0 then (-8 : ℤ) else if i.1 = 1 then -1 else if i.1 = 2 then 1 else 8) j ≠ 0 ∧
      ((fun i : Fin 4 => if i.1 = 0 then (-8 : ℤ) else if i.1 = 1 then -1 else if i.1 = 2 then 1 else 8) j).natAbs ≤ 8 :=
  forall_fin4_coeff (by decide) (by decide) (by decide) (by decide)

private lemma quad_unit_coeffs_mod3 :
    ∀ j : Fin 4, (fun i : Fin 4 => if i.1 = 0 then (-1 : ℤ) else if i.1 = 1 then -8 else if i.1 = 2 then 8 else 1) j ≠ 0 ∧
      ((fun i : Fin 4 => if i.1 = 0 then (-1 : ℤ) else if i.1 = 1 then -8 else if i.1 = 2 then 8 else 1) j).natAbs ≤ 8 :=
  forall_fin4_coeff (by decide) (by decide) (by decide) (by decide)

private lemma golden_lucasU_71_fib4 {p : ℕ} (hp_odd : p % 2 = 1) (hp1 : 1 ≤ 2 * p) :
    (lucasU 7 1 p : ℝ) * 3 = (Nat.fib (4 * p) : ℝ) ∧
    3 * lucasU 7 1 p = (Nat.fib (4 * p) : ℤ) ∧
    Nat.fib (4 * p) = Nat.fib (2 * p) * (Nat.fib (2 * p + 1) + Nat.fib (2 * p - 1)) ∧
    (Nat.fib (2 * p) : ℤ) ∣ lucasU 7 1 p ∧
    Real.goldenRatio ^ (2 * p) - Real.goldenConj ^ (2 * p) = √5 * (Nat.fib (2 * p) : ℝ) := by
  have hφ : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hψ : Real.goldenConj ^ 2 = Real.goldenConj + 1 := Real.goldenConj_sq
  have hφψ : Real.goldenRatio * Real.goldenConj = -1 := Real.goldenRatio_mul_goldenConj
  have hφ_sub_ψ : Real.goldenRatio - Real.goldenConj = √5 := Real.goldenRatio_sub_goldenConj
  have hsqrt5_pos : 0 < √5 := Real.sqrt_pos.mpr (by norm_num)
  have h4φ : Real.goldenRatio ^ 4 = 3 * Real.goldenRatio + 2 := by
    calc Real.goldenRatio ^ 4 = (Real.goldenRatio + 1) ^ 2 := by rw [← hφ]; ring
      _ = Real.goldenRatio ^ 2 + 2 * Real.goldenRatio + 1 := by ring
      _ = 3 * Real.goldenRatio + 2 := by rw [hφ]; ring
  have h4ψ : Real.goldenConj ^ 4 = 3 * Real.goldenConj + 2 := by
    calc Real.goldenConj ^ 4 = (Real.goldenConj + 1) ^ 2 := by rw [← hψ]; ring
      _ = Real.goldenConj ^ 2 + 2 * Real.goldenConj + 1 := by ring
      _ = 3 * Real.goldenConj + 2 := by rw [hψ]; ring
  have h4_sum : Real.goldenRatio ^ 4 + Real.goldenConj ^ 4 = 7 := by
    have hadd := Real.goldenRatio_add_goldenConj
    linarith
  have hα1 : quadEmbed71 (quadAlpha 7 1) = Real.goldenRatio ^ 4 := by
    simp [quadEmbed71, quadAlpha]
  have hβ1 : quadEmbed71 (quadBeta 7 1) = Real.goldenConj ^ 4 := by
    simp only [quadEmbed71, quadBeta, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    push_cast
    linarith
  have hU_fib4 : (lucasU 7 1 p : ℝ) * 3 = (Nat.fib (4 * p) : ℝ) := by
    have h1 := congrArg quadEmbed71 (quadAlpha_pow_sub_quadBeta_pow 7 1 p)
    simp only [map_sub, map_pow, map_mul, map_intCast, hα1, hβ1, ← pow_mul] at h1
    have hdiff_R : Real.goldenRatio ^ 4 - Real.goldenConj ^ 4 = 3 * √5 := by
      rw [h4φ, h4ψ]
      linear_combination 3 * hφ_sub_ψ
    have hbinet := Real.coe_fib_eq (4 * p)
    have hfib4_R : (Nat.fib (4 * p) : ℝ) * √5 = Real.goldenRatio ^ (4 * p) - Real.goldenConj ^ (4 * p) := by
      rw [hbinet, div_mul_cancel₀ _ hsqrt5_pos.ne']
    rw [hdiff_R, ← hfib4_R] at h1
    have h2 : ((lucasU 7 1 p : ℝ) * 3 - (Nat.fib (4 * p) : ℝ)) * √5 = 0 := by linarith
    rcases mul_eq_zero.mp h2 with hzero | hs
    · linarith
    · exact absurd hs hsqrt5_pos.ne'
  have hU_fib4Z : 3 * lucasU 7 1 p = (Nat.fib (4 * p) : ℤ) := by
    exact_mod_cast (by linarith : (3 : ℝ) * (lucasU 7 1 p : ℝ) = ((Nat.fib (4 * p) : ℕ) : ℝ))
  have hfib4_factor : Nat.fib (4 * p) = Nat.fib (2 * p) * (Nat.fib (2 * p + 1) + Nat.fib (2 * p - 1)) := by
    have hL : (Nat.fib (2 * p + 1) + Nat.fib (2 * p - 1) : ℝ) =
        Real.goldenRatio ^ (2 * p) + Real.goldenConj ^ (2 * p) := by
      rw [Real.coe_fib_eq (2 * p + 1), Real.coe_fib_eq (2 * p - 1)]
      have h1 : Real.goldenRatio ^ (2 * p + 1) = Real.goldenRatio ^ (2 * p) * Real.goldenRatio := pow_succ _ _
      have h2 : Real.goldenConj ^ (2 * p + 1) = Real.goldenConj ^ (2 * p) * Real.goldenConj := pow_succ _ _
      have h3 : Real.goldenRatio ^ (2 * p) = Real.goldenRatio ^ (2 * p - 1) * Real.goldenRatio := by
        rw [← pow_succ, Nat.sub_add_cancel hp1]
      have h4 : Real.goldenConj ^ (2 * p) = Real.goldenConj ^ (2 * p - 1) * Real.goldenConj := by
        rw [← pow_succ, Nat.sub_add_cancel hp1]
      have hid : Real.goldenRatio ^ (2 * p - 1) = -(Real.goldenRatio ^ (2 * p) * Real.goldenConj) := by
        calc
          Real.goldenRatio ^ (2 * p - 1) = Real.goldenRatio ^ (2 * p - 1) * (-(Real.goldenRatio * Real.goldenConj)) := by
            rw [hφψ]; ring
          _ = -(Real.goldenRatio ^ (2 * p - 1) * Real.goldenRatio * Real.goldenConj) := by ring
          _ = -(Real.goldenRatio ^ (2 * p) * Real.goldenConj) := by rw [← h3]
      have hid2 : Real.goldenConj ^ (2 * p - 1) = -(Real.goldenConj ^ (2 * p) * Real.goldenRatio) := by
        calc
          Real.goldenConj ^ (2 * p - 1) = Real.goldenConj ^ (2 * p - 1) * (-(Real.goldenRatio * Real.goldenConj)) := by
            rw [hφψ]; ring
          _ = -(Real.goldenConj ^ (2 * p - 1) * Real.goldenConj * Real.goldenRatio) := by ring
          _ = -(Real.goldenConj ^ (2 * p) * Real.goldenRatio) := by rw [← h4]
      rw [h1, h2, hid, hid2]
      have hnum : (Real.goldenRatio ^ (2 * p) * Real.goldenRatio - Real.goldenConj ^ (2 * p) * Real.goldenConj) +
          (-(Real.goldenRatio ^ (2 * p) * Real.goldenConj) - -(Real.goldenConj ^ (2 * p) * Real.goldenRatio)) =
          (Real.goldenRatio ^ (2 * p) + Real.goldenConj ^ (2 * p)) * (Real.goldenRatio - Real.goldenConj) := by ring
      rw [← add_div, hnum, hφ_sub_ψ, mul_div_cancel_right₀ _ hsqrt5_pos.ne']
    have hR : ((Nat.fib (4 * p) : ℕ) : ℝ) =
        ((Nat.fib (2 * p) * (Nat.fib (2 * p + 1) + Nat.fib (2 * p - 1)) : ℕ) : ℝ) := by
      push_cast
      rw [hL, Real.coe_fib_eq (4 * p), Real.coe_fib_eq (2 * p), div_mul_eq_mul_div]
      congr 1
      have h42 : (4 * p : ℕ) = 2 * p + 2 * p := by omega
      rw [h42, pow_add, pow_add]
      ring
    exact_mod_cast hR
  have hfib_dvd_U : (Nat.fib (2 * p) : ℤ) ∣ lucasU 7 1 p := by
    obtain ⟨q, hq⟩ := fib_lucas_div_three_of_odd hp_odd
    have h1 : 3 * lucasU 7 1 p = 3 * ((Nat.fib (2 * p) : ℤ) * (q : ℤ)) := by
      rw [hU_fib4Z, hfib4_factor, hq]
      push_cast
      ring
    exact ⟨q, mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) h1⟩
  have hfib2p_R : Real.goldenRatio ^ (2 * p) - Real.goldenConj ^ (2 * p) = √5 * (Nat.fib (2 * p) : ℝ) := by
    rw [Real.coe_fib_eq (2 * p), mul_div_cancel₀ _ hsqrt5_pos.ne']
  exact ⟨hU_fib4, hU_fib4Z, hfib4_factor, hfib_dvd_U, hfib2p_R⟩

/-- **Theorem 4(2)**: On the unit torus `P_L = 7, Q_L = 1`, for every odd prime `p ≥ 7`,
an explicit 4-term homogeneous sum with fixed coefficient height `H = 8` satisfies
`0 < |Σ(u)| < |α^p - β^p|` (so nonvanishing modulo `α^p - β^p`) while
`Nat.fib (2 * p) ∣ Int.gcd (quadNorm 7 1 Σ) (lucasU 7 1 p)` (exponential GCD breakdown). -/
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
      (Nat.fib (2 * p) : ℤ) ∣ Int.gcd (quadNorm 7 1 sigmaVal) (lucasU 7 1 p) := by
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  have hφ : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hψ : Real.goldenConj ^ 2 = Real.goldenConj + 1 := Real.goldenConj_sq
  have hφψ : Real.goldenRatio * Real.goldenConj = -1 := Real.goldenRatio_mul_goldenConj
  have hφ_sub_ψ : Real.goldenRatio - Real.goldenConj = √5 := Real.goldenRatio_sub_goldenConj
  have hsqrt5_pos : 0 < √5 := Real.sqrt_pos.mpr (by norm_num)
  have h4φ : Real.goldenRatio ^ 4 = 3 * Real.goldenRatio + 2 := by
    calc Real.goldenRatio ^ 4 = (Real.goldenRatio + 1) ^ 2 := by rw [← hφ]; ring
    _ = Real.goldenRatio ^ 2 + 2 * Real.goldenRatio + 1 := by ring
    _ = 3 * Real.goldenRatio + 2 := by rw [hφ]; ring
  have h4ψ : Real.goldenConj ^ 4 = 3 * Real.goldenConj + 2 := by
    calc Real.goldenConj ^ 4 = (Real.goldenConj + 1) ^ 2 := by rw [← hψ]; ring
    _ = Real.goldenConj ^ 2 + 2 * Real.goldenConj + 1 := by ring
    _ = 3 * Real.goldenConj + 2 := by rw [hψ]; ring
  have h4_sum : Real.goldenRatio ^ 4 + Real.goldenConj ^ 4 = 7 := by
    have hadd := Real.goldenRatio_add_goldenConj
    linarith
  have hα1 : quadEmbed71 (quadAlpha 7 1) = Real.goldenRatio ^ 4 := by
    simp [quadEmbed71, quadAlpha]
  have hβ1 : quadEmbed71 (quadBeta 7 1) = Real.goldenConj ^ 4 := by
    simp only [quadEmbed71, quadBeta, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    push_cast
    linarith
  have hα2 : quadEmbed71Conj (quadAlpha 7 1) = Real.goldenConj ^ 4 := by
    simp [quadEmbed71Conj, quadAlpha]
  have hβ2 : quadEmbed71Conj (quadBeta 7 1) = Real.goldenRatio ^ 4 := by
    simp only [quadEmbed71Conj, quadBeta, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    push_cast
    linarith
  have hprod_4 : Real.goldenRatio ^ 4 * Real.goldenConj ^ 4 = 1 := by
    rw [← mul_pow, hφψ]; norm_num
  have hprod_4' : Real.goldenConj ^ 4 * Real.goldenRatio ^ 4 = 1 := by
    linarith
  have hpow_simp_gen : ∀ (x y : ℝ), x * y = 1 → ∀ (k : ℕ) (_hk : k ≤ p),
      x ^ k * y ^ (p - k) =
        if p ≤ 2 * k then x ^ (2 * k - p) else y ^ (p - 2 * k) := by
    intro x y hxy k hk
    split_ifs with h2k
    · have h1 : k = (2 * k - p) + (p - k) := by omega
      conv_lhs => arg 1; rw [h1]
      rw [pow_add, mul_assoc, ← mul_pow, hxy, one_pow, mul_one]
    · have h1 : p - k = k + (p - 2 * k) := by omega
      conv_lhs => arg 2; rw [h1]
      rw [pow_add, ← mul_assoc, ← mul_pow, hxy, one_pow, one_mul]
  have hnorm_embed71 : ∀ z : QuadRing 7 1,
      (quadNorm 7 1 z : ℝ) = quadEmbed71 z * quadEmbed71Conj z := by
    intro z
    simp only [quadNorm, quadEmbed71, quadEmbed71Conj, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    push_cast
    calc
      (z.1 : ℝ) ^ 2 + 7 * (z.1 : ℝ) * (z.2 : ℝ) + 1 * (z.2 : ℝ) ^ 2
          = (z.1 : ℝ) ^ 2 + (Real.goldenRatio ^ 4 + Real.goldenConj ^ 4) * (z.1 : ℝ) * (z.2 : ℝ) +
              (Real.goldenRatio ^ 4 * Real.goldenConj ^ 4) * (z.2 : ℝ) ^ 2 := by
        rw [h4_sum, hprod_4]
      _ = ((z.1 : ℝ) + (z.2 : ℝ) * Real.goldenRatio ^ 4) *
            ((z.1 : ℝ) + (z.2 : ℝ) * Real.goldenConj ^ 4) := by ring
  obtain ⟨hU_fib4, hU_fib4Z, hfib4_factor, hfib_dvd_U, hfib2p_R⟩ :=
    golden_lucasU_71_fib4 hp_odd (by omega)
  have hfinish : ∀ (u : Fin 4 → ℕ) (c : Fin 4 → ℤ),
      StrictMono u → (∀ j : Fin 4, u j < p) →
      (∀ j : Fin 4, c j ≠ 0 ∧ (c j).natAbs ≤ 8) →
      (let sigmaVal : QuadRing 7 1 :=
        ∑ j : Fin 4, (c j : QuadRing 7 1) * quadAlpha 7 1 ^ (u j) * quadBeta 7 1 ^ (p - u j)
       quadEmbed71 sigmaVal = 21 * √5 * (Nat.fib (2 * p) : ℝ) ∧
       quadEmbed71Conj sigmaVal = -(21 * √5 * (Nat.fib (2 * p) : ℝ))) →
      ∃ (u' : Fin 4 → ℕ) (c' : Fin 4 → ℤ),
        StrictMono u' ∧ (∀ j : Fin 4, u' j < p) ∧
        (∀ j : Fin 4, c' j ≠ 0 ∧ (c' j).natAbs ≤ 8) ∧
        let sigmaVal : QuadRing 7 1 :=
          ∑ j : Fin 4, (c' j : QuadRing 7 1) * quadAlpha 7 1 ^ (u' j) * quadBeta 7 1 ^ (p - u' j)
        0 < |quadEmbed71 sigmaVal| ∧
        |quadEmbed71 sigmaVal| < |quadEmbed71 (quadAlpha 7 1 ^ p - quadBeta 7 1 ^ p)| ∧
        ¬ (quadAlpha 7 1 ^ p - quadBeta 7 1 ^ p ∣ sigmaVal) ∧
        (Nat.fib (2 * p) : ℤ) ∣ Int.gcd (quadNorm 7 1 sigmaVal) (lucasU 7 1 p) := by
    intro u c hu_mono hu_lt hc hsigma_vals
    refine ⟨u, c, hu_mono, hu_lt, hc, ?_⟩
    dsimp only
    set sigmaVal : QuadRing 7 1 :=
      ∑ j : Fin 4, (c j : QuadRing 7 1) * quadAlpha 7 1 ^ (u j) * quadBeta 7 1 ^ (p - u j)
    have hfib_pos : 0 < Nat.fib (2 * p) := by
      have h1 : 0 < Nat.fib 14 := by decide
      have h2 : Nat.fib 14 ≤ Nat.fib (2 * p) := Nat.fib_mono (by omega)
      omega
    have hL_gt21 : 21 < Nat.fib (2 * p + 1) + Nat.fib (2 * p - 1) := by
      have h1 : 843 = Nat.fib 15 + Nat.fib 13 := by decide
      have h2 : Nat.fib 15 ≤ Nat.fib (2 * p + 1) := Nat.fib_mono (by omega)
      have h3 : Nat.fib 13 ≤ Nat.fib (2 * p - 1) := Nat.fib_mono (by omega)
      omega
    have hsigma_pos : 0 < |quadEmbed71 sigmaVal| := by
      rw [hsigma_vals.1, abs_of_pos (by positivity)]
      positivity
    have hdiff_embed : quadEmbed71 (quadAlpha 7 1 ^ p - quadBeta 7 1 ^ p) =
        √5 * (Nat.fib (4 * p) : ℝ) := by
      have h1 := congrArg quadEmbed71 (quadAlpha_pow_sub_quadBeta_pow 7 1 p)
      simp only [map_sub, map_pow, map_mul, map_intCast, hα1, hβ1] at h1
      have h4 : Real.goldenRatio ^ 4 - Real.goldenConj ^ 4 = 3 * √5 := by
        rw [h4φ, h4ψ]
        linear_combination 3 * hφ_sub_ψ
      rw [map_sub, map_pow, map_pow, hα1, hβ1, h1, h4]
      calc (lucasU 7 1 p : ℝ) * (3 * √5) = √5 * ((lucasU 7 1 p : ℝ) * 3) := by ring
        _ = √5 * (Nat.fib (4 * p) : ℝ) := by rw [hU_fib4]
    have hdiff_conj : quadEmbed71Conj (quadAlpha 7 1 ^ p - quadBeta 7 1 ^ p) =
        -(√5 * (Nat.fib (4 * p) : ℝ)) := by
      have h1 := congrArg quadEmbed71Conj (quadAlpha_pow_sub_quadBeta_pow 7 1 p)
      simp only [map_sub, map_pow, map_mul, map_intCast, hα2, hβ2] at h1
      have h4 : Real.goldenConj ^ 4 - Real.goldenRatio ^ 4 = -(3 * √5) := by
        rw [h4φ, h4ψ]
        linear_combination -3 * hφ_sub_ψ
      rw [map_sub, map_pow, map_pow, hα2, hβ2, h1, h4]
      calc (lucasU 7 1 p : ℝ) * -(3 * √5) = -(√5 * ((lucasU 7 1 p : ℝ) * 3)) := by ring
        _ = -(√5 * (Nat.fib (4 * p) : ℝ)) := by rw [hU_fib4]
    have hsigma_lt : |quadEmbed71 sigmaVal| < |quadEmbed71 (quadAlpha 7 1 ^ p - quadBeta 7 1 ^ p)| := by
      rw [hsigma_vals.1, hdiff_embed, hfib4_factor]
      push_cast
      have hfib_posR : (0 : ℝ) < (Nat.fib (2 * p) : ℝ) := Nat.cast_pos.mpr hfib_pos
      have hL_posR : (0 : ℝ) < (Nat.fib (2 * p + 1) : ℝ) + (Nat.fib (2 * p - 1) : ℝ) := by
        exact_mod_cast (by omega : 0 < Nat.fib (2 * p + 1) + Nat.fib (2 * p - 1))
      rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
      have hL_R : (21 : ℝ) < ((Nat.fib (2 * p + 1) : ℝ) + (Nat.fib (2 * p - 1) : ℝ)) := by
        exact_mod_cast hL_gt21
      nlinarith [mul_pos hsqrt5_pos hfib_posR]
    have hndvd : ¬ (quadAlpha 7 1 ^ p - quadBeta 7 1 ^ p ∣ sigmaVal) := by
      intro hdvd
      obtain ⟨q, hq⟩ := hdvd
      have hq1 : |quadEmbed71 sigmaVal| =
          |quadEmbed71 (quadAlpha 7 1 ^ p - quadBeta 7 1 ^ p)| * |quadEmbed71 q| := by
        have := congrArg quadEmbed71 hq
        rw [map_mul] at this
        rw [this, abs_mul]
      have hq2 : |quadEmbed71Conj sigmaVal| =
          |quadEmbed71Conj (quadAlpha 7 1 ^ p - quadBeta 7 1 ^ p)| * |quadEmbed71Conj q| := by
        have := congrArg quadEmbed71Conj hq
        rw [map_mul] at this
        rw [this, abs_mul]
      have hdiff_pos : 0 < |quadEmbed71 (quadAlpha 7 1 ^ p - quadBeta 7 1 ^ p)| :=
        lt_trans hsigma_pos hsigma_lt
      have hq1_lt : |quadEmbed71 q| < 1 := by
        nlinarith [abs_nonneg (quadEmbed71 q)]
      have hconj_eq1 : |quadEmbed71Conj sigmaVal| = |quadEmbed71 sigmaVal| := by
        rw [hsigma_vals.1, hsigma_vals.2, abs_neg]
      have hconj_eq2 : |quadEmbed71Conj (quadAlpha 7 1 ^ p - quadBeta 7 1 ^ p)| =
          |quadEmbed71 (quadAlpha 7 1 ^ p - quadBeta 7 1 ^ p)| := by
        rw [hdiff_embed, hdiff_conj, abs_neg]
      have hq2_lt : |quadEmbed71Conj q| < 1 := by
        rw [hconj_eq1, hconj_eq2] at hq2
        nlinarith [abs_nonneg (quadEmbed71Conj q)]
      have hnorm_q_lt : |(quadNorm 7 1 q : ℝ)| < 1 := by
        rw [hnorm_embed71 q, abs_mul]
        have h1 : |quadEmbed71 q| * |quadEmbed71Conj q| < 1 * 1 :=
          mul_lt_mul' hq1_lt.le hq2_lt (abs_nonneg _) zero_lt_one
        linarith
      have hnorm_q_zero : quadNorm 7 1 q = 0 := by
        have hlt_int : |quadNorm 7 1 q| < 1 := by exact_mod_cast hnorm_q_lt
        rcases abs_lt.mp hlt_int with ⟨hlo, hhi⟩
        omega
      have hnorm_sigma_zero : quadNorm 7 1 sigmaVal = 0 := by
        rw [hq, quadNorm_mul, hnorm_q_zero, mul_zero]
      have hnorm_sigma_nz : (quadNorm 7 1 sigmaVal : ℝ) ≠ 0 := by
        rw [hnorm_embed71 sigmaVal, hsigma_vals.1, hsigma_vals.2]
        intro h0
        have hsq_pos : 0 < (21 * √5 * (Nat.fib (2 * p) : ℝ)) ^ 2 := by positivity
        linarith
      exact hnorm_sigma_nz (by simp [hnorm_sigma_zero])
    have hsigma_eq : sigmaVal = 7 * (quadAlpha 7 1 - quadBeta 7 1) * (Nat.fib (2 * p) : QuadRing 7 1) := by
      apply quadEmbed71_inj
      · rw [hsigma_vals.1]
        simp only [map_mul, map_sub, map_natCast, map_ofNat, hα1, hβ1]
        have h4 : Real.goldenRatio ^ 4 - Real.goldenConj ^ 4 = 3 * √5 := by
          rw [h4φ, h4ψ]
          linear_combination 3 * hφ_sub_ψ
        rw [h4]; ring
      · rw [hsigma_vals.2]
        simp only [map_mul, map_sub, map_natCast, map_ofNat, hα2, hβ2]
        have h4 : Real.goldenConj ^ 4 - Real.goldenRatio ^ 4 = -(3 * √5) := by
          rw [h4φ, h4ψ]
          linear_combination -3 * hφ_sub_ψ
        rw [h4]; ring
    have hfib_dvd_norm : (Nat.fib (2 * p) : ℤ) ∣ quadNorm 7 1 sigmaVal := by
      rw [hsigma_eq, quadNorm_mul]
      have hnorm_nat : quadNorm 7 1 (Nat.fib (2 * p) : QuadRing 7 1) = (Nat.fib (2 * p) : ℤ) ^ 2 := by
        simp [quadNorm, QuadRing.fst_natCast, QuadRing.snd_natCast]
      rw [hnorm_nat]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by norm_num)) _
    exact ⟨hsigma_pos, hsigma_lt, hndvd, Int.dvd_coe_gcd hfib_dvd_norm hfib_dvd_U⟩
  have hp_mod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hp_mod4 with hp1 | hp3
  · set m := p / 4
    have hp_def : 4 * m + 1 = p := by
      have hdm := Nat.div_add_mod p 4
      rw [hp1] at hdm
      exact hdm
    have hp9 : p ≠ 9 := by
      rintro rfl
      exact absurd hp (by decide)
    have hm3 : 3 ≤ m := by omega
    obtain ⟨⟨hm01, hm12, hm23⟩, ⟨hl0, hl1, hl2, hl3⟩, ⟨h2m_le, h2m1_le, h2u0_lt, h2u1_lt⟩⟩ :=
      quad_unit_bounds_mod1 m p hm3 hp_def
    let u : Fin 4 → ℕ := fun i =>
      if i.1 = 0 then m else if i.1 = 1 then m + 1 else if i.1 = 2 then 3 * m else 3 * m + 1
    let c : Fin 4 → ℤ := fun i =>
      if i.1 = 0 then -8 else if i.1 = 1 then -1 else if i.1 = 2 then 1 else 8
    have hu0 : u 0 = m := rfl
    have hu1 : u 1 = m + 1 := rfl
    have hu2 : u 2 = 3 * m := rfl
    have hu3 : u 3 = 3 * m + 1 := rfl
    have hc0 : c 0 = -8 := rfl
    have hc1 : c 1 = -1 := rfl
    have hc2 : c 2 = 1 := rfl
    have hc3 : c 3 = 8 := rfl
    have hu_mono : StrictMono u := strictMono_fin4 hm01 hm12 hm23
    have hu_lt : ∀ j : Fin 4, u j < p := forall_fin4_lt hl0 hl1 hl2 hl3
    have hc : ∀ j : Fin 4, c j ≠ 0 ∧ (c j).natAbs ≤ 8 := quad_unit_coeffs_mod1
    refine hfinish u c hu_mono hu_lt hc ?_
    dsimp only
    obtain ⟨he0, he1, he2, he3, _, _⟩ := quad_unit_exp_mod1 m p hm3 hp_def
    obtain ⟨hφ_comb, hψ_comb⟩ := golden_comb_mod1 m p hm3 hp_def
    constructor
    · rw [quadEmbed71_sum4, hα1, hβ1, hu0, hu1, hu2, hu3, hc0, hc1, hc2, hc3]
      push_cast
      rw [hpow_simp_gen _ _ hprod_4 m hl0.le, ite_eq_right h2u0_lt,
          hpow_simp_gen _ _ hprod_4 (m + 1) hl1.le, ite_eq_right h2u1_lt,
          hpow_simp_gen _ _ hprod_4 (3 * m) hl2.le, ite_eq_left h2m_le,
          hpow_simp_gen _ _ hprod_4 (3 * m + 1) hl3.le, ite_eq_left h2m1_le]
      simp_rw [← pow_mul]
      rw [he0, he1, he2, he3]
      calc
        -(8 : ℝ) * Real.goldenConj ^ (8 * m + 4) + -(1 : ℝ) * Real.goldenConj ^ (8 * m - 4) +
            (1 : ℝ) * Real.goldenRatio ^ (8 * m - 4) + (8 : ℝ) * Real.goldenRatio ^ (8 * m + 4)
            = (8 * Real.goldenRatio ^ (8 * m + 4) + Real.goldenRatio ^ (8 * m - 4)) -
                (8 * Real.goldenConj ^ (8 * m + 4) + Real.goldenConj ^ (8 * m - 4)) := by ring
        _ = 21 * (Real.goldenRatio ^ (2 * p) - Real.goldenConj ^ (2 * p)) := by rw [hφ_comb, hψ_comb]; ring
        _ = 21 * √5 * (Nat.fib (2 * p) : ℝ) := by rw [hfib2p_R]; ring
    · rw [quadEmbed71Conj_sum4, hα2, hβ2, hu0, hu1, hu2, hu3, hc0, hc1, hc2, hc3]
      push_cast
      rw [hpow_simp_gen _ _ hprod_4' m hl0.le, ite_eq_right h2u0_lt,
          hpow_simp_gen _ _ hprod_4' (m + 1) hl1.le, ite_eq_right h2u1_lt,
          hpow_simp_gen _ _ hprod_4' (3 * m) hl2.le, ite_eq_left h2m_le,
          hpow_simp_gen _ _ hprod_4' (3 * m + 1) hl3.le, ite_eq_left h2m1_le]
      simp_rw [← pow_mul]
      rw [he0, he1, he2, he3]
      calc
        -(8 : ℝ) * Real.goldenRatio ^ (8 * m + 4) + -(1 : ℝ) * Real.goldenRatio ^ (8 * m - 4) +
            (1 : ℝ) * Real.goldenConj ^ (8 * m - 4) + (8 : ℝ) * Real.goldenConj ^ (8 * m + 4)
            = -((8 * Real.goldenRatio ^ (8 * m + 4) + Real.goldenRatio ^ (8 * m - 4)) -
                (8 * Real.goldenConj ^ (8 * m + 4) + Real.goldenConj ^ (8 * m - 4))) := by ring
        _ = -(21 * (Real.goldenRatio ^ (2 * p) - Real.goldenConj ^ (2 * p))) := by rw [hφ_comb, hψ_comb]; ring
        _ = -(21 * √5 * (Nat.fib (2 * p) : ℝ)) := by rw [hfib2p_R]; ring
  · set m := p / 4
    have hp_def : 4 * m + 3 = p := by
      have hdm := Nat.div_add_mod p 4
      rw [hp3] at hdm
      exact hdm
    have hm1 : 1 ≤ m := by omega
    obtain ⟨⟨hm01, hm12, hm23⟩, ⟨hl0, hl1, hl2, hl3⟩, ⟨h2m_le, h2m1_le, h2u0_lt, h2u1_lt⟩⟩ :=
      quad_unit_bounds_mod3 m p hm1 hp_def
    let u : Fin 4 → ℕ := fun i =>
      if i.1 = 0 then m else if i.1 = 1 then m + 1 else if i.1 = 2 then 3 * m + 2 else 3 * m + 3
    let c : Fin 4 → ℤ := fun i =>
      if i.1 = 0 then -1 else if i.1 = 1 then -8 else if i.1 = 2 then 8 else 1
    have hu0 : u 0 = m := rfl
    have hu1 : u 1 = m + 1 := rfl
    have hu2 : u 2 = 3 * m + 2 := rfl
    have hu3 : u 3 = 3 * m + 3 := rfl
    have hc0 : c 0 = -1 := rfl
    have hc1 : c 1 = -8 := rfl
    have hc2 : c 2 = 8 := rfl
    have hc3 : c 3 = 1 := rfl
    have hu_mono : StrictMono u := strictMono_fin4 hm01 hm12 hm23
    have hu_lt : ∀ j : Fin 4, u j < p := forall_fin4_lt hl0 hl1 hl2 hl3
    have hc : ∀ j : Fin 4, c j ≠ 0 ∧ (c j).natAbs ≤ 8 := quad_unit_coeffs_mod3
    refine hfinish u c hu_mono hu_lt hc ?_
    dsimp only
    obtain ⟨he0, he1, he2, he3, _, _⟩ := quad_unit_exp_mod3 m p hm1 hp_def
    obtain ⟨hφ_comb, hψ_comb⟩ := golden_comb_mod3 m p hm1 hp_def
    constructor
    · rw [quadEmbed71_sum4, hα1, hβ1, hu0, hu1, hu2, hu3, hc0, hc1, hc2, hc3]
      push_cast
      rw [hpow_simp_gen _ _ hprod_4 m hl0.le, ite_eq_right h2u0_lt,
          hpow_simp_gen _ _ hprod_4 (m + 1) hl1.le, ite_eq_right h2u1_lt,
          hpow_simp_gen _ _ hprod_4 (3 * m + 2) hl2.le, ite_eq_left h2m_le,
          hpow_simp_gen _ _ hprod_4 (3 * m + 3) hl3.le, ite_eq_left h2m1_le]
      simp_rw [← pow_mul]
      rw [he0, he1, he2, he3]
      calc
        -(1 : ℝ) * Real.goldenConj ^ (8 * m + 12) + -(8 : ℝ) * Real.goldenConj ^ (8 * m + 4) +
            (8 : ℝ) * Real.goldenRatio ^ (8 * m + 4) + (1 : ℝ) * Real.goldenRatio ^ (8 * m + 12)
            = (Real.goldenRatio ^ (8 * m + 12) + 8 * Real.goldenRatio ^ (8 * m + 4)) -
                (Real.goldenConj ^ (8 * m + 12) + 8 * Real.goldenConj ^ (8 * m + 4)) := by ring
        _ = 21 * (Real.goldenRatio ^ (2 * p) - Real.goldenConj ^ (2 * p)) := by rw [hφ_comb, hψ_comb]; ring
        _ = 21 * √5 * (Nat.fib (2 * p) : ℝ) := by rw [hfib2p_R]; ring
    · rw [quadEmbed71Conj_sum4, hα2, hβ2, hu0, hu1, hu2, hu3, hc0, hc1, hc2, hc3]
      push_cast
      rw [hpow_simp_gen _ _ hprod_4' m hl0.le, ite_eq_right h2u0_lt,
          hpow_simp_gen _ _ hprod_4' (m + 1) hl1.le, ite_eq_right h2u1_lt,
          hpow_simp_gen _ _ hprod_4' (3 * m + 2) hl2.le, ite_eq_left h2m_le,
          hpow_simp_gen _ _ hprod_4' (3 * m + 3) hl3.le, ite_eq_left h2m1_le]
      simp_rw [← pow_mul]
      rw [he0, he1, he2, he3]
      calc
        -(1 : ℝ) * Real.goldenRatio ^ (8 * m + 12) + -(8 : ℝ) * Real.goldenRatio ^ (8 * m + 4) +
            (8 : ℝ) * Real.goldenConj ^ (8 * m + 4) + (1 : ℝ) * Real.goldenConj ^ (8 * m + 12)
            = -((Real.goldenRatio ^ (8 * m + 12) + 8 * Real.goldenRatio ^ (8 * m + 4)) -
                (Real.goldenConj ^ (8 * m + 12) + 8 * Real.goldenConj ^ (8 * m + 4))) := by ring
        _ = -(21 * (Real.goldenRatio ^ (2 * p) - Real.goldenConj ^ (2 * p))) := by rw [hφ_comb, hψ_comb]; ring
        _ = -(21 * √5 * (Nat.fib (2 * p) : ℝ)) := by rw [hfib2p_R]; ring

/-! ## Layer 5: Base-10 Repunit Corollary (Eliminating Arbitrary-Weight Collisions Without `LIT-P007`) -/

/-- **Base-10 Repunit Corollary**: For any prime `p`, weight `w ≥ 2`, strictly increasing exponents
`0 ≤ u₀ < ... < u_{w-1} < p`, and arbitrary non-zero integer coefficients `|c_j| ≤ H`
(including `5 ∣ c_j`), if `(10^p - 1) ∤ ∑ c_j 10^{u_j}`, then
`Int.gcd (∑ c_j 10^{u_j}) ((10^p - 1)/9) ≤ (w * carryMergeHeight 10 5 H (w - 1)) ^ B_w * 10 ^ (2 * B_w)`. -/
theorem base_ten_repunit_eliminates_arbitrary_weight_collisions
    {p w H : ℕ} (hp : Nat.Prime p) (hw : 2 ≤ w) (hH : 1 ≤ H)
    (u : Fin w → ℕ) (hu_mono : StrictMono u) (hu_lt : ∀ j : Fin w, u j < p)
    (c : Fin w → ℤ) (hc : ∀ j : Fin w, c j ≠ 0 ∧ (c j).natAbs ≤ H)
    (hne : ¬ ((10 : ℤ) ^ p - 1 ∣ ∑ j : Fin w, c j * (10 : ℤ) ^ (u j))) :
    Int.gcd (∑ j : Fin w, c j * (10 : ℤ) ^ (u j)) (((10 : ℤ) ^ p - 1) / 9) ≤
      (w * carryMergeHeight 10 5 H (w - 1)) ^ (dirichletBound p (w - 1)) *
        10 ^ (2 * dirichletBound p (w - 1)) := by
  have h5_prime : Nat.Prime 5 := by decide
  have : Fact (Nat.Prime 5) := ⟨h5_prime⟩
  have hval : padicValInt 5 (10 : ℤ) = 1 := by
    have h2 : padicValInt 5 (2 : ℤ) = 0 := padicValInt.eq_zero_iff.mpr (Or.inr (Or.inr (by norm_num)))
    have hmul := padicValInt_mul_eq_succ (p := 5) (a := (2 : ℤ)) (by norm_num)
    simpa [show (2 : ℤ) * ((5 : ℕ) : ℤ) = 10 by norm_num, h2] using hmul
  have hdvd_rep : ((10 : ℤ) ^ p - 1) / 9 ∣ (10 : ℤ) ^ p - 1 := by
    have h9 : (9 : ℤ) ∣ (10 : ℤ) ^ p - 1 := by
      have h10 : (10 : ℤ) ≡ 1 [ZMOD 9] := by decide
      have hp10 := h10.pow p
      simpa using Int.modEq_iff_dvd.mp hp10.symm
    exact Int.ediv_dvd_of_dvd h9
  have hgcd_le :
      Int.gcd (∑ j : Fin w, c j * (10 : ℤ) ^ (u j)) (((10 : ℤ) ^ p - 1) / 9) ≤
        Int.gcd (∑ j : Fin w, c j * (10 : ℤ) ^ (u j)) ((10 : ℤ) ^ p - 1) := by
    have h10_pos : 0 < (10 : ℤ) ^ p - 1 := by
      have : (10 : ℤ) ^ 1 ≤ (10 : ℤ) ^ p := pow_le_pow_right₀ (by norm_num) hp.one_lt.le
      linarith
    have hgcd_pos : 0 < Int.gcd (∑ j : Fin w, c j * (10 : ℤ) ^ (u j)) ((10 : ℤ) ^ p - 1) := by
      rw [Int.gcd_pos_iff]
      exact Or.inr h10_pos.ne'
    refine Nat.le_of_dvd hgcd_pos ?_
    have hd1 : ((Int.gcd (∑ j : Fin w, c j * (10 : ℤ) ^ (u j)) (((10 : ℤ) ^ p - 1) / 9) : ℕ) : ℤ) ∣
        ∑ j : Fin w, c j * (10 : ℤ) ^ (u j) := Int.gcd_dvd_left _ _
    have hd2 : ((Int.gcd (∑ j : Fin w, c j * (10 : ℤ) ^ (u j)) (((10 : ℤ) ^ p - 1) / 9) : ℕ) : ℤ) ∣
        (10 : ℤ) ^ p - 1 := (Int.gcd_dvd_right _ _).trans hdvd_rep
    exact Int.dvd_gcd hd1 hd2
  exact hgcd_le.trans (moving_exp_poly_gcd_bound_general (by norm_num) h5_prime hval hp hw hH u
    hu_mono hu_lt c hc hne)

end ToricCyclicResultantGcd
