/-
Copyright (c) 2026 Yanze Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yanze Zhang
-/
import RationalNormKummerSieve.Core

/-!
# RationalNormKummerSieve — Top-Level Library Entry

Mechanized Lean 4 (v4.36.0 + Mathlib v4.36.0) companion library for:
*Rational-Norm Projected Kummer–Selberg Upper-Bound Sieves and Singular-Series Spike Flattening
on Pre-Cyclotomic Shifted Primes*.

Import `RationalNormKummerSieve` to access all five layers (19 public theorems) under the
`RationalNormKummerSieve` namespace. Run `lake env lean scripts/AxiomAudit.lean` to verify
that every theorem depends solely on Lean's standard foundational axioms
`{propext, Classical.choice, Quot.sound}`.
-/
