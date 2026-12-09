/-
Copyright (c) 2026 Yanze Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yanze Zhang
-/
import ToricCyclicResultantGcd.Core

/-!
# ToricCyclicResultantGcd — Top-Level Library Entry

Mechanized Lean 4 (v4.36.0 + Mathlib v4.36.0) companion library for:
*Effective Subexponential Greatest Common Divisor Bounds for Moving Exponential Polynomials
and Toric Orbits Without the Subspace Theorem*.

Import `ToricCyclicResultantGcd` to access all five layers (17 public theorems and structural
lemmas, 100% unconditional with zero external hypotheses) under the `ToricCyclicResultantGcd`
namespace. Run `lake env lean scripts/AxiomAudit.lean` to verify that every declaration depends
solely on Lean's standard foundational axioms `{propext, Classical.choice, Quot.sound}`.
-/
