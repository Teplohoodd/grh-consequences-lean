/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import Mathlib

/-!
# Shifting a vertical line of integration

If `f` is holomorphic on the closed strip `a ≤ Re z ≤ b`, integrable on the two boundary lines and
uniformly small far up and down the strip, then `∫ f(a + it) dt = ∫ f(b + it) dt`.
This follows from Cauchy's theorem for rectangles by letting the height go to infinity.
-/

open Complex Set Filter Topology MeasureTheory intervalIntegral

namespace GRHConsequences

theorem integral_vertical_eq_of_strip {f : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : DifferentiableOn ℂ f {z | a ≤ z.re ∧ z.re ≤ b})
    {g : ℝ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (hfg : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖f z‖ ≤ g |z.im|)
    (ha : Integrable fun t : ℝ => f (a + t * I)) (hb : Integrable fun t : ℝ => f (b + t * I)) :
    ∫ t : ℝ, f (a + t * I) = ∫ t : ℝ, f (b + t * I) := by
  -- the vertical part of the rectangle boundary integral
  set V : ℝ → ℂ := fun T =>
    I • (∫ y in -T..T, f (b + y * I)) - I • ∫ y in -T..T, f (a + y * I) with hV
  -- the horizontal parts
  set H : ℝ → ℂ := fun T =>
    (∫ x in a..b, f (x + T * I)) - ∫ x in a..b, f (x + (-T) * I) with hH
  have hVH : ∀ T : ℝ, V T = H T := by
    intro T
    have hrect := integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a, -T⟩ ⟨b, T⟩ ?_
    · simp only at hrect
      push_cast at hrect
      simp only [hV, hH]
      linear_combination hrect
    · refine hf.mono fun z hz => ?_
      rw [mem_reProdIm] at hz
      simp only at hz
      rw [uIcc_of_le hab] at hz
      exact ⟨hz.1.1, hz.1.2⟩
  have hnormH : ∀ T : ℝ, 0 ≤ T → ‖H T‖ ≤ 2 * (g T * |b - a|) := by
    intro T hT
    have h1 : ∀ s : ℝ, |s| = T → ‖∫ x in a..b, f (x + s * I)‖ ≤ g T * |b - a| := by
      intro s hs
      refine norm_integral_le_of_norm_le_const fun x hx => ?_
      rw [uIoc_of_le hab] at hx
      have hre : ((x : ℂ) + s * I).re = x := by simp
      have him : ((x : ℂ) + s * I).im = s := by simp
      have := hfg ((x : ℂ) + s * I) (by rw [hre]; exact hx.1.le) (by rw [hre]; exact hx.2)
      rwa [him, hs] at this
    calc ‖H T‖ ≤ ‖∫ x in a..b, f (x + T * I)‖ + ‖∫ x in a..b, f (x + (-T) * I)‖ := norm_sub_le _ _
      _ ≤ g T * |b - a| + g T * |b - a| := by
          gcongr
          · exact h1 T (abs_of_nonneg hT)
          · refine h1 (-T) ?_
            push_cast; rw [abs_neg, abs_of_nonneg hT]
      _ = 2 * (g T * |b - a|) := by ring
  have hlimH : Tendsto H atTop (𝓝 0) := by
    have h0 : Tendsto (fun T => 2 * (g T * |b - a|)) atTop (𝓝 0) := by
      simpa using (hg.mul_const |b - a|).const_mul 2
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_ge_atTop 0] with T hT
    exact hnormH T hT
  have hlimV : Tendsto V atTop
      (𝓝 (I • (∫ t : ℝ, f (b + t * I)) - I • ∫ t : ℝ, f (a + t * I))) := by
    refine Tendsto.sub (Tendsto.const_smul ?_ I) (Tendsto.const_smul ?_ I)
    · exact intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id
    · exact intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id
  have hlimV' : Tendsto V atTop (𝓝 0) := hlimH.congr fun T => (hVH T).symm
  have := tendsto_nhds_unique hlimV hlimV'
  rw [← smul_sub, smul_eq_zero] at this
  rcases this with h | h
  · exact absurd h I_ne_zero
  · exact (sub_eq_zero.mp h).symm

end GRHConsequences
