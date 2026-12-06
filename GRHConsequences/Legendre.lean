/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import GRHConsequences.Main

/-!
# The least quadratic non-residue under GRH

Assuming GRH, for every `ε > 0` there is `C` such that for every odd prime `p` there is a
quadratic non-residue `n ≤ C (log p)^(2+ε)`. In particular Vinogradov's conjecture
`n(p) = O(p^ε)` holds, in a much stronger form.
-/

open Complex

namespace GRHConsequences

/-- The quadratic character mod `p` as a complex Dirichlet character. -/
noncomputable def quadChar (p : ℕ) [Fact p.Prime] : DirichletCharacter ℂ p :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

lemma quadChar_apply (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    quadChar p a = ((quadraticChar (ZMod p) a : ℤ) : ℂ) := rfl

lemma quadChar_ne_one (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : quadChar p ≠ 1 := by
  intro h
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one hchar
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0, quadraticChar_zero] at ha; norm_num at ha
  have h1 : quadChar p a = 1 := by
    rw [h]; exact MulChar.one_apply (Ne.isUnit ha0)
  rw [quadChar_apply, ha] at h1
  norm_num at h1

/-- **Least quadratic non-residue under GRH.** -/
theorem exists_quadratic_nonresidue_le (hGRH : DirichletLNonvanishingRightOfHalf) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ C * Real.log p ^ (2 + ε) ∧ legendreSym p n = -1 := by
  obtain ⟨C₀, hC₀⟩ := exists_nonresidue_le hGRH hε
  refine ⟨C₀ * 2 ^ (2 + ε), fun p _ hp => ?_⟩
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  obtain ⟨n, hn0, hcop, hχn, hnle⟩ := hC₀ p (quadChar p) (quadChar_ne_one p hp)
  refine ⟨n, hn0, ?_, ?_⟩
  · -- `log (p+1) ≤ 2 log p`
    have hlogp : 0 < Real.log p := Real.log_pos (by linarith)
    have hlog1 : 0 < Real.log (p + 1) := Real.log_pos (by linarith)
    have hle : Real.log (p + 1) ≤ 2 * Real.log p := by
      rw [← Real.log_rpow (by linarith)]
      refine Real.log_le_log (by linarith) ?_
      norm_num; nlinarith
    have hC0 : 0 < C₀ := by
      have hpos : (0 : ℝ) < n := by exact_mod_cast hn0
      have hlp : 0 < Real.log (p + 1) ^ (2 + ε) := Real.rpow_pos_of_pos hlog1 _
      by_contra hneg; push Not at hneg
      nlinarith
    calc (n : ℝ) ≤ C₀ * Real.log (p + 1) ^ (2 + ε) := hnle
      _ ≤ C₀ * (2 * Real.log p) ^ (2 + ε) := by gcongr
      _ = C₀ * 2 ^ (2 + ε) * Real.log p ^ (2 + ε) := by
          rw [Real.mul_rpow (by norm_num) hlogp.le]; ring
  · have hne : ((n : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_natCast]
      exact ((ZMod.isUnit_iff_coprime n p).mpr hcop).ne_zero
    rcases legendreSym.eq_one_or_neg_one p hne with h | h
    · exfalso; apply hχn
      rw [quadChar_apply]
      have : quadraticChar (ZMod p) (n : ZMod p) = 1 := by
        simpa [legendreSym] using h
      rw [this]; simp
    · exact h

end GRHConsequences
