import ToricCyclicResultantGcd

/-!
# Zero-Trust Axiom Audit Script

Run via:
```bash
lake env lean scripts/AxiomAudit.lean
```
Verifies that all 17 public theorems and lemmas in `ToricCyclicResultantGcd` compile
unconditionally without `sorryAx`, custom `axiom`, or external `Prop` hypotheses, relying
exclusively on `{propext, Classical.choice, Quot.sound}`.
-/

-- Layer 1: Simultaneous modular Dirichlet pigeonhole approximation
#print axioms ToricCyclicResultantGcd.dirichletBound_spec
#print axioms ToricCyclicResultantGcd.dirichletBound_le_rpow
#print axioms ToricCyclicResultantGcd.exists_simultaneous_mod_approx

-- Layer 2: Cyclic a-circulant resultant matrix M_R (divisibility, p-adic lock, weighted L¹ bound)
#print axioms ToricCyclicResultantGcd.cyclicResultantMatrix_dvd_det
#print axioms ToricCyclicResultantGcd.cyclicResultantMatrix_det_ne_zero_of_unique_padic_min
#print axioms ToricCyclicResultantGcd.cyclicResultantMatrix_det_natAbs_bound

-- Layer 3: Carry-merge induction & Theorems 1, 2, 3 (box GAP, multivariate toric, moving exp)
#print axioms ToricCyclicResultantGcd.carryMergeHeight_le_rpow
#print axioms ToricCyclicResultantGcd.exists_collision_free_carry_merge
#print axioms ToricCyclicResultantGcd.toric_box_coprime_gcd_bound
#print axioms ToricCyclicResultantGcd.multivariate_toric_gcd_bound
#print axioms ToricCyclicResultantGcd.moving_exp_poly_gcd_bound_coprime
#print axioms ToricCyclicResultantGcd.moving_exp_poly_gcd_bound_general

-- Layer 4: Sharpness counterexamples & Theorem 4 (quadratic Lucas non-unit vs unit-torus breakdown)
#print axioms ToricCyclicResultantGcd.perfect_power_base_binomial_exponential_gcd
#print axioms ToricCyclicResultantGcd.composite_exponent_binomial_exponential_gcd
#print axioms ToricCyclicResultantGcd.quadNorm_mul
#print axioms ToricCyclicResultantGcd.quadratic_lucas_nonunit_homog_gcd_bound
#print axioms ToricCyclicResultantGcd.quadratic_lucas_unit_torus_exponential_breakdown

-- Layer 5: Base-10 repunit arbitrary-weight collision bound (zero-axiom replacement of LIT-P007)
#print axioms ToricCyclicResultantGcd.base_ten_repunit_eliminates_arbitrary_weight_collisions
