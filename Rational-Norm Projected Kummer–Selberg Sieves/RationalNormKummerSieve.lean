/-
Copyright (c) 2026 Yanze Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yanze Zhang
-/
import RationalNormKummerSieve.Core

/-!
# RationalNormKummerSieve — Top-Level Library Entry

Standalone Lean 4 (`v4.36.0` + `Mathlib v4.36.0`) formalization library for extremal
level-truncated Selberg `Λ²`-sieve bounds, local stem-field root dichotomies, rational-norm
Kummer–Selberg exchange inequalities, and odd-prime singular-series spike flattening.

Import `RationalNormKummerSieve` to access all five layers (19 public theorems) under the
`RationalNormKummerSieve` namespace. Run `lake env lean scripts/AxiomAudit.lean` to verify
that every theorem depends solely on Lean's standard foundational axioms
`{propext, Classical.choice, Quot.sound}`.
-/
