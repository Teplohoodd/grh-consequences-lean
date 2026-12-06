/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import Mathlib

/-!
# The Perron-type kernel `1 / s²`

We prove, for `y > 0`,

  `(1 / 2π) ∫_ℝ y ^ (2 + i t) / (2 + i t)² dt = log⁺ y`,

by Mellin inversion of the function `u ↦ log⁺ (1 / u)`, whose Mellin transform is `1 / s²`.
-/

open Complex Set Filter Topology MeasureTheory Asymptotics

namespace GRHConsequences

/-- `u ↦ -log u` on `(0, 1]`, zero elsewhere. -/
noncomputable def perronKernel : ℝ → ℂ := (Ioc 0 1).indicator (fun u => -(Real.log u : ℂ))

private noncomputable def oneIoc : ℝ → ℂ := (Ioc 0 1).indicator (fun _ => 1)

private lemma perronKernel_eq :
    perronKernel = fun t : ℝ => (-1 : ℂ) • ((Real.log t : ℂ) * oneIoc t) := by
  ext t
  simp only [perronKernel, oneIoc, smul_eq_mul]
  by_cases ht : t ∈ Ioc (0 : ℝ) 1
  · simp [indicator_of_mem ht, Complex.real_smul]
  · simp [indicator_of_notMem ht]

lemma hasMellin_perronKernel {s : ℂ} (hs : 0 < s.re) : HasMellin perronKernel s (1 / s ^ 2) := by
  have hmeas : Measurable oneIoc := measurable_const.indicator measurableSet_Ioc
  have hbdd : ∀ t, ‖oneIoc t‖ ≤ 1 := by
    intro t; simp only [oneIoc]
    by_cases ht : t ∈ Ioc (0 : ℝ) 1
    · simp [indicator_of_mem ht]
    · simp [indicator_of_notMem ht]
  have hloc : LocallyIntegrableOn oneIoc (Ioi 0) := by
    refine (LocallyIntegrable.locallyIntegrableOn ?_ _)
    refine fun x => ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
    refine Measure.integrableOn_of_bounded (M := 1) ?_ hmeas.aestronglyMeasurable ?_
    · simp [Real.volume_ball]
    · exact Eventually.of_forall hbdd
  have htop : oneIoc =O[atTop] (· ^ (-(s.re + 1))) := by
    refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    simp only [oneIoc]
    rw [indicator_of_notMem]
    simp only [mem_Ioc, not_and, not_le]; intro; exact ht
  have hbot : oneIoc =O[𝓝[>] 0] (· ^ (-(0 : ℝ))) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
    simpa using hbdd t
  obtain ⟨hconv, hderiv⟩ :=
    mellin_hasDerivAt_of_isBigO_rpow hloc htop (by linarith) hbot (by simpa using hs)
  -- `mellin oneIoc = 1 / z` near `s`
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have heq : mellin oneIoc =ᶠ[𝓝 s] fun z => z⁻¹ := by
    filter_upwards [hU.mem_nhds hs] with z hz
    have := (hasMellin_one_Ioc hz).2
    rw [one_div] at this
    exact this
  have hs0 : s ≠ 0 := by intro h; rw [h, zero_re] at hs; exact lt_irrefl _ hs
  have hderiv' : HasDerivAt (mellin oneIoc) (-(s ^ 2)⁻¹) s :=
    (hasDerivAt_inv hs0).congr_of_eventuallyEq heq
  have hval : mellin (fun t : ℝ => Real.log t • oneIoc t) s = -(s ^ 2)⁻¹ :=
    hderiv.unique hderiv'
  rw [perronKernel_eq]
  have hconv' : MellinConvergent (fun t : ℝ => (Real.log t : ℂ) * oneIoc t) s := by
    simpa only [Complex.real_smul] using hconv
  have hval' : mellin (fun t : ℝ => (Real.log t : ℂ) * oneIoc t) s = -(s ^ 2)⁻¹ := by
    simpa only [Complex.real_smul] using hval
  constructor
  · exact hconv'.const_smul (-1 : ℂ)
  · rw [mellin_const_smul, hval', smul_eq_mul, neg_one_mul, neg_neg, one_div]

lemma perronKernel_apply_of_pos {u : ℝ} (hu : 0 < u) :
    perronKernel u = ((max 0 (-Real.log u) : ℝ) : ℂ) := by
  simp only [perronKernel]
  by_cases h1 : u ≤ 1
  · rw [indicator_of_mem (show u ∈ Ioc (0 : ℝ) 1 from ⟨hu, h1⟩), max_eq_right (by linarith [Real.log_nonpos hu.le h1])]
    push_cast; ring
  · rw [indicator_of_notMem (fun h : u ∈ Ioc (0 : ℝ) 1 => h1 h.2)]
    push Not at h1
    rw [max_eq_left (by linarith [Real.log_pos h1])]
    simp

lemma continuousAt_perronKernel {u : ℝ} (hu : 0 < u) : ContinuousAt perronKernel u := by
  have heq : perronKernel =ᶠ[𝓝 u] fun u => ((max 0 (-Real.log u) : ℝ) : ℂ) := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    exact perronKernel_apply_of_pos hv
  refine ContinuousAt.congr ?_ heq.symm
  exact Complex.continuous_ofReal.continuousAt.comp
    (continuousAt_const.max (Real.continuousAt_log hu.ne').neg)

lemma ofReal_inv_cpow_neg {y : ℝ} (hy : 0 < y) (w : ℂ) :
    ((y⁻¹ : ℝ) : ℂ) ^ (-w) = (y : ℂ) ^ w := by
  rw [ofReal_inv, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hy.le]; exact Real.pi_ne_zero.symm),
    cpow_neg, inv_inv]

/-- **Perron's formula for the kernel `1/s²`.** For `y > 0`,
`(1/2π) ∫ y^(2+it) / (2+it)² dt = log⁺ y`. -/
theorem perron_one_div_sq {y : ℝ} (hy : 0 < y) :
    (1 / (2 * Real.pi) : ℝ) •
      ∫ t : ℝ, (y : ℂ) ^ (((2 : ℝ) : ℂ) + t * I) / (((2 : ℝ) : ℂ) + t * I) ^ 2 =
      ((max 0 (Real.log y) : ℝ) : ℂ) := by
  have hmel : ∀ t : ℝ, mellin perronKernel (((2 : ℝ) : ℂ) + t * I) =
      1 / (((2 : ℝ) : ℂ) + t * I) ^ 2 := by
    intro t
    have hre : 0 < (((2 : ℝ) : ℂ) + t * I).re := by
      rw [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_re, ofReal_im]; norm_num
    exact (hasMellin_perronKernel hre).2
  have hre2 : ∀ t : ℝ, (((2 : ℝ) : ℂ) + t * I).re = 2 := by
    intro t; rw [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_re, ofReal_im]; ring
  have hnorm : ∀ t : ℝ, ‖((2 : ℝ) : ℂ) + t * I‖ ^ 2 = 4 + t ^ 2 := by
    intro t
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre2]
    have : (((2 : ℝ) : ℂ) + t * I).im = t := by
      rw [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]; ring
    rw [this]; ring
  have hconv : MellinConvergent perronKernel ((2 : ℝ) : ℂ) :=
    (hasMellin_perronKernel (by rw [ofReal_re]; norm_num)).1
  have hint : Integrable (fun t : ℝ => 1 / (((2 : ℝ) : ℂ) + t * I) ^ 2) := by
    refine integrable_inv_one_add_sq.mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      have hne : ∀ t : ℝ, (((2 : ℝ) : ℂ) + t * I) ^ 2 ≠ 0 := by
        intro t h
        have h2 : (((2 : ℝ) : ℂ) + t * I) = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
        have := hre2 t
        rw [h2, zero_re] at this
        norm_num at this
      simp only [one_div]
      exact Continuous.inv₀ (by fun_prop) hne
    · refine Eventually.of_forall fun t => ?_
      rw [norm_div, norm_one, norm_pow, hnorm t, one_div]
      gcongr; norm_num
  have hvert : VerticalIntegrable (mellin perronKernel) 2 := by
    unfold VerticalIntegrable
    exact hint.congr (Eventually.of_forall fun t => (hmel t).symm)
  have hinv := mellinInv_mellin_eq 2 perronKernel (x := y⁻¹) (inv_pos.mpr hy) hconv hvert
    (continuousAt_perronKernel (inv_pos.mpr hy))
  rw [perronKernel_apply_of_pos (inv_pos.mpr hy), Real.log_inv, neg_neg] at hinv
  rw [← hinv, mellinInv]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  rw [hmel t, ← ofReal_inv_cpow_neg hy, smul_eq_mul, mul_one_div]

end GRHConsequences
