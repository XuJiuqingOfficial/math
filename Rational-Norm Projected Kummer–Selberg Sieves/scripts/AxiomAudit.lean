import RationalNormKummerSieve

/-!
# Zero-Trust Axiom Audit Script

Run via:
```bash
lake env lean scripts/AxiomAudit.lean
```
Verifies that all 19 public theorems in `RationalNormKummerSieve` compile without `sorryAx`
or any custom `axiom`, relying exclusively on `{propext, Classical.choice, Quot.sound}`.
-/

-- Layer 1: Extremal closure of Mathlib's Selberg Λ²-sieve
#print axioms RationalNormKummerSieve.selbergGainSum_ge_one
#print axioms RationalNormKummerSieve.selbergGainSum_pos
#print axioms RationalNormKummerSieve.selbergOptWeights_one_and_support
#print axioms RationalNormKummerSieve.upperMoebius_lambdaSquared_selbergOptWeights
#print axioms RationalNormKummerSieve.selberg_mainSum_optWeights_eq_inv_gainSum
#print axioms RationalNormKummerSieve.abs_selbergOptWeights_le_one
#print axioms RationalNormKummerSieve.selberg_sieve_fundamental_level_bound

-- Layer 2: Local stem-field {m, 0} root dichotomy & Kummer character orthogonality
#print axioms RationalNormKummerSieve.stem_field_degree_one_root_dichotomy
#print axioms RationalNormKummerSieve.stem_field_degree_one_root_dichotomy_real
#print axioms RationalNormKummerSieve.kummer_character_orthogonality_indicator
#print axioms RationalNormKummerSieve.kummer_character_orthogonality_indicator_mul
#print axioms RationalNormKummerSieve.kummer_character_orthogonality_indicator_re

-- Layer 3: Unconditional rational-norm Kummer–Selberg exchange upper bound
#print axioms RationalNormKummerSieve.kummer_selberg_rational_norm_exchange_bound

-- Layer 4: Heath-Brown interval dichotomy, distribution exponent & singular-series spike flattening
#print axioms RationalNormKummerSieve.heath_brown_typeI_typeII_interval_dichotomy
#print axioms RationalNormKummerSieve.rational_norm_distribution_level_and_stem_multiplier
#print axioms RationalNormKummerSieve.cyclotomic_hecke_primorial_spike_flattening

-- Layer 5: Master closure under explicit analytic remainder hypothesis & base-10 specialization
#print axioms RationalNormKummerSieve.rational_norm_kummer_sieve_master_theorem
#print axioms RationalNormKummerSieve.rational_norm_kummer_sieve_flattening_corollary
#print axioms RationalNormKummerSieve.base_ten_shifted_prime_kummer_sieve_bound
