/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import Mathlib

/-!
# A polynomial bound for Dirichlet L-functions in the half-plane `Re s > 0`

For a nontrivial Dirichlet character `χ` modulo `q` and `Re s > 0` we prove
`‖L(χ, s)‖ ≤ (q + 1) * ‖s‖ / Re s`.

The proof is the classical one: by Abel summation `L(χ, s) = s ∫₁^∞ A(t) t^{-s-1} dt`
for `Re s > 1`, where `A(t) = ∑_{1 ≤ n ≤ t} χ(n)` is bounded by `q + 1`. The right-hand side is
holomorphic on `Re s > 0` (it is a Mellin transform), so by the identity theorem the two sides
agree on `Re s > 0`, and the integral is estimated trivially.
-/

open Finset Complex Filter Asymptotics MeasureTheory Set Topology

namespace GRHConsequences

variable {q : ℕ} [NeZero q]

lemma sum_range_natCast_eq_sum (f : ZMod q → ℂ) :
    ∑ k ∈ range q, f (k : ZMod q) = ∑ a : ZMod q, f a := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne q)).symm⟩
  rw [← Fin.sum_univ_eq_sum_range (fun k => f (k : ZMod (n+1)))]
  refine Fintype.sum_congr _ _ fun i => ?_
  congr 1
  exact Fin.cast_val_eq_self i

/-- Partial sums of a `q`-periodic sequence with mean zero and values of norm `≤ 1` are bounded
by `q`. -/
lemma norm_sum_range_le_of_sum_eq_zero (f : ZMod q → ℂ) (hf : ∑ a, f a = 0)
    (hf1 : ∀ a, ‖f a‖ ≤ 1) (n : ℕ) : ‖∑ k ∈ range n, f (k : ZMod q)‖ ≤ q := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < q
    · calc ‖∑ k ∈ range n, f k‖ ≤ ∑ k ∈ range n, ‖f k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ range n, (1 : ℝ) := sum_le_sum fun k _ => hf1 _
        _ = n := by simp
        _ ≤ q := by exact_mod_cast hn.le
    · push Not at hn
      obtain ⟨m, rfl⟩ : ∃ m, n = q + m := ⟨n - q, by omega⟩
      rw [sum_range_add, sum_range_natCast_eq_sum, hf, zero_add]
      have : ∑ k ∈ range m, f ((q + k : ℕ) : ZMod q) = ∑ k ∈ range m, f (k : ZMod q) := by
        refine sum_congr rfl fun k _ => ?_
        simp
      rw [this]
      exact ih m (by have := NeZero.pos q; omega)

/-- The summatory function `A(t) = ∑_{1 ≤ n ≤ t} χ(n)`. -/
noncomputable def charSum (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ k ∈ Icc 1 ⌊t⌋₊, χ k

lemma norm_sum_Icc_le (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ Icc 1 n, χ k‖ ≤ q + 1 := by
  have h1 : ∑ k ∈ Icc 1 n, χ k = ∑ k ∈ range (n + 1), χ k - ∑ k ∈ range 1, χ k := by
    rw [← Finset.sum_Ico_eq_sub _ (by omega : 1 ≤ n + 1)]
    rfl
  rw [h1]
  refine (norm_sub_le _ _).trans ?_
  gcongr
  · exact norm_sum_range_le_of_sum_eq_zero (fun a => χ a)
      (MulChar.sum_eq_zero_of_ne_one hχ) (fun a => DirichletCharacter.norm_le_one χ a) _
  · simpa using DirichletCharacter.norm_le_one χ 0

lemma norm_charSum_le (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (t : ℝ) :
    ‖charSum χ t‖ ≤ q + 1 :=
  norm_sum_Icc_le χ hχ _

omit [NeZero q] in
lemma measurable_charSum (χ : DirichletCharacter ℂ q) : Measurable (charSum χ) :=
  (measurable_from_nat (f := fun n => ∑ k ∈ Icc 1 n, χ k)).comp Nat.measurable_floor

/-- The integral `s ∫₁^∞ A(t) t^{-s-1} dt`. -/
noncomputable def abelL (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  s * ∫ t in Ioi (1 : ℝ), charSum χ t * (t : ℂ) ^ (-(s + 1))

/-- The function whose Mellin transform at `-s` is the integral in `abelL`. -/
noncomputable def charSumOne (χ : DirichletCharacter ℂ q) : ℝ → ℂ :=
  (Ioi (1 : ℝ)).indicator (charSum χ)

omit [NeZero q] in
lemma integral_eq_mellin (χ : DirichletCharacter ℂ q) (s : ℂ) :
    ∫ t in Ioi (1 : ℝ), charSum χ t * (t : ℂ) ^ (-(s + 1)) = mellin (charSumOne χ) (-s) := by
  rw [mellin, charSumOne]
  have : ∀ t : ℝ, (t : ℂ) ^ (-s - 1) • (Ioi (1 : ℝ)).indicator (charSum χ) t =
      (Ioi (1 : ℝ)).indicator (fun t => charSum χ t * (t : ℂ) ^ (-(s + 1))) t := by
    intro t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · simp only [indicator_of_mem ht, smul_eq_mul]
      rw [mul_comm]; congr 2; ring
    · simp [indicator_of_notMem ht]
  simp_rw [this]
  rw [setIntegral_indicator measurableSet_Ioi]
  congr 1
  rw [Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi zero_le_one)]

lemma differentiableAt_abelL (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) : DifferentiableAt ℂ (abelL χ) s := by
  have hmeas : Measurable (charSumOne χ) := (measurable_charSum χ).indicator measurableSet_Ioi
  have hbdd : ∀ t, ‖charSumOne χ t‖ ≤ q + 1 := by
    intro t
    rw [charSumOne]
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · rw [indicator_of_mem ht]; exact norm_charSum_le χ hχ t
    · rw [indicator_of_notMem ht, norm_zero]; positivity
  have hloc : LocallyIntegrableOn (charSumOne χ) (Ioi 0) := by
    refine (LocallyIntegrable.locallyIntegrableOn ?_ _)
    refine fun x => ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
    refine Measure.integrableOn_of_bounded (M := q + 1) ?_ hmeas.aestronglyMeasurable ?_
    · simp [Real.volume_ball]
    · exact Eventually.of_forall hbdd
  have hmel : DifferentiableAt ℂ (mellin (charSumOne χ)) (-s) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -s.re - 1) hloc ?_ ?_ ?_ ?_
    · refine IsBigO.of_bound (q + 1) (Eventually.of_forall fun t => ?_)
      simpa using hbdd t
    · simpa using hs
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      rw [charSumOne, indicator_of_notMem]
      simp only [Set.mem_Ioi, not_lt]; exact ht.2.le
    · simp
  have : abelL χ = fun s => s * mellin (charSumOne χ) (-s) := by
    ext s; rw [abelL, integral_eq_mellin]
  rw [this]
  exact differentiableAt_id.mul (hmel.comp s differentiableAt_id.neg)

lemma LFunction_eq_abelL_of_one_lt_re (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 1 < s.re) : DirichletCharacter.LFunction χ s = abelL χ s := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs, abelL]
  refine LSeries_eq_mul_integral _ le_rfl (by linarith) (χ.LSeriesSummable_of_one_lt_re hs) ?_
  refine IsBigO.of_bound (q + 1) (Eventually.of_forall fun n => ?_)
  simpa using norm_sum_Icc_le χ hχ n

lemma LFunction_eq_abelL (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s = abelL χ s := by
  set U : Set ℂ := {s | 0 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) U :=
    ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn).analyticOnNhd hU
  have hA : AnalyticOnNhd ℂ (abelL χ) U :=
    (show DifferentiableOn ℂ (abelL χ) U from
      fun z hz => (differentiableAt_abelL χ hχ hz).differentiableWithinAt).analyticOnNhd hU
  have hconv : Convex ℝ U := convex_halfSpace_re_gt 0
  refine hL.eqOn_of_preconnected_of_eventuallyEq hA hconv.isPreconnected
    (show (2 : ℂ) ∈ U by simp [U]) ?_ hs
  have hV : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hV.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
  exact LFunction_eq_abelL_of_one_lt_re χ hχ hz

/-- **Polynomial bound** for `L(χ, s)` in `Re s > 0`, `χ` nontrivial. -/
theorem norm_LFunction_le (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (q + 1) * ‖s‖ / s.re := by
  rw [LFunction_eq_abelL χ hχ hs, abelL, norm_mul]
  have hint : IntegrableOn (fun t : ℝ => t ^ (-s.re - 1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  have hval : ∫ t in Ioi (1 : ℝ), t ^ (-s.re - 1) = 1 / s.re := by
    rw [integral_Ioi_rpow_of_lt (by linarith) one_pos]
    simp
  have hle : ‖∫ t in Ioi (1 : ℝ), charSum χ t * (t : ℂ) ^ (-(s + 1))‖ ≤ (q + 1) * (1 / s.re) := by
    rw [← hval, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hint.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht0]
    have : (-(s + 1)).re = -s.re - 1 := by simp; ring
    rw [this]
    gcongr
    exact norm_charSum_le χ hχ t
  calc ‖s‖ * ‖∫ t in Ioi (1 : ℝ), charSum χ t * (t : ℂ) ^ (-(s + 1))‖
      ≤ ‖s‖ * ((q + 1) * (1 / s.re)) := by gcongr
    _ = (q + 1) * ‖s‖ / s.re := by ring

end GRHConsequences
