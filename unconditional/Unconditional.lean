/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import Main
import GRHConsequences

/-!
# Unconditional versions

`LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf` is the main theorem of the
Lean formalization of Alpöge's proof of GRH for Dirichlet L-functions. Its statement is, word for
word, the hypothesis `GRHConsequences.DirichletLNonvanishingRightOfHalf` used in this library, so
the conditional theorems become unconditional.
-/

/-- **Unconditional Ankeny-type bound.** -/
theorem exists_nonresidue_le_unconditional {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∃ n : ℕ, 0 < n ∧ n.Coprime q ∧ χ n ≠ 1 ∧ (n : ℝ) ≤ C * Real.log (q + 1) ^ (2 + ε) :=
  GRHConsequences.exists_nonresidue_le LFunction_ne_zero_of_half_lt_re hε

/-- **Unconditional bound for the least quadratic non-residue.** -/
theorem exists_quadratic_nonresidue_le_unconditional {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ C * Real.log p ^ (2 + ε) ∧ legendreSym p n = -1 :=
  GRHConsequences.exists_quadratic_nonresidue_le LFunction_ne_zero_of_half_lt_re hε
