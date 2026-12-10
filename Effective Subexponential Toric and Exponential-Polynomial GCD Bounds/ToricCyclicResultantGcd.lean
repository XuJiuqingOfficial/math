/-
Copyright (c) 2026 Yanze Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yanze Zhang
-/
import ToricCyclicResultantGcd.Core

/-!
# ToricCyclicResultantGcd — Top-Level Library Entry

Standalone Lean 4 (`v4.36.0` + `Mathlib v4.36.0`) formalization library for effective
subexponential greatest common divisor upper bounds on moving exponential polynomials,
multivariate toric orbits, and non-unit quadratic Lucas sequences via simultaneous modular
Dirichlet approximation and integer `a`-circulant resultant matrices.

Import `ToricCyclicResultantGcd` to access all five layers (18 public theorems, 100%
unconditional with zero external hypotheses) under the `ToricCyclicResultantGcd` namespace.
Run `lake env lean scripts/AxiomAudit.lean` to verify that every declaration depends solely
on Lean's standard foundational axioms `{propext, Classical.choice, Quot.sound}`.
-/
