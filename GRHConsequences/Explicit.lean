/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import GRHConsequences.LogDeriv
import GRHConsequences.Kernel
import GRHConsequences.ContourShift

/-!
# An explicit-formula bound under GRH

Assuming GRH, for `0 < δ ≤ 1` there is `C` such that for every nontrivial Dirichlet character
`χ` mod `q` and `x ≥ 1`,

  `‖∑ₙ Λ(n) χ(n) log⁺(x/n)‖ ≤ C x^(1/2+δ) log (2(q+1))`.

Proof: by Perron's formula for the kernel `1/s²` the sum is `(1/2π) ∫ Φ(2+it) dt` with
`Φ(s) = -L'/L(χ,s) x^s / s²`; under GRH `Φ` is holomorphic on `Re s > 1/2`, so the line of
integration can be moved to `Re s = 1/2 + δ`, where `L'/L` is bounded by `LogDeriv.lean`.
-/

open Complex Set Filter Topology MeasureTheory ArithmeticFunction

namespace GRHConsequences

/-! ### An integrable majorant -/

lemma log_mul_div_le {B t : ℝ} (hB : 1 ≤ Real.log B) (hB0 : 0 < B) :
    Real.log (B * (|t| + 4)) / (1 / 4 + t ^ 2) ≤ 40 * Real.log B * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
  set u := 1 + |t| with hu
  have hu1 : 1 ≤ u := by simp [hu]
  have hu0 : 0 < u := by linarith
  have hlog4 : Real.log (|t| + 4) ≤ 4 * u ^ (1 / 2 : ℝ) := by
    have h1 := Real.log_le_rpow_div (x := |t| + 4) (by positivity) (by norm_num : (0 : ℝ) < 1 / 2)
    have h2 : (|t| + 4) ^ (1 / 2 : ℝ) ≤ (4 * u) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by simp [hu]; linarith [abs_nonneg t]) (by norm_num)
    rw [Real.mul_rpow (by norm_num) hu0.le] at h2
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h4] at h2
    linarith
  have hnum : Real.log (B * (|t| + 4)) ≤ 5 * Real.log B * u ^ (1 / 2 : ℝ) := by
    rw [Real.log_mul hB0.ne' (by positivity)]
    have : 1 ≤ u ^ (1 / 2 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
    nlinarith
  have hden : 1 / (1 / 4 + t ^ 2) ≤ 8 / u ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : u ^ 2 ≤ 2 * (1 + t ^ 2) := by
      simp only [hu]; nlinarith [sq_abs t, abs_nonneg t, sq_nonneg (|t| - 1)]
    nlinarith
  have hpow : u ^ (1 / 2 : ℝ) / u ^ 2 = u ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub hu0]; norm_num
  have hlogpos : 0 ≤ Real.log (B * (|t| + 4)) := by
    rw [Real.log_mul hB0.ne' (by positivity)]
    have : 0 ≤ Real.log (|t| + 4) := Real.log_nonneg (by linarith [abs_nonneg t])
    linarith
  calc Real.log (B * (|t| + 4)) / (1 / 4 + t ^ 2)
      = Real.log (B * (|t| + 4)) * (1 / (1 / 4 + t ^ 2)) := by ring
    _ ≤ (5 * Real.log B * u ^ (1 / 2 : ℝ)) * (8 / u ^ 2) := by
        gcongr
    _ = 40 * Real.log B * (u ^ (1 / 2 : ℝ) / u ^ 2) := by ring
    _ = 40 * Real.log B * u ^ (-(3 / 2 : ℝ)) := by rw [hpow]

lemma integrable_majorant : Integrable fun t : ℝ => (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
  have h : ((Module.finrank ℝ ℝ : ℕ) : ℝ) < 3 / 2 := by rw [Module.finrank_self]; norm_num
  have := integrable_one_add_norm (E := ℝ) (μ := volume) h
  simp only [Real.norm_eq_abs] at this
  exact this

/-! ### The integrand -/

variable {q : ℕ} [NeZero q]

/-- `Φ(s) = -L'/L(χ, s) x^s / s²`. -/
noncomputable def perronIntegrand (χ : DirichletCharacter ℂ q) (x : ℝ) (s : ℂ) : ℂ :=
  -(deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s) *
    (x : ℂ) ^ s / s ^ 2

lemma differentiableAt_perronIntegrand (hGRH : DirichletLNonvanishingRightOfHalf)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ (perronIntegrand χ x) s := by
  have hL := DirichletCharacter.differentiable_LFunction hχ
  have hLs : DirichletCharacter.LFunction χ s ≠ 0 := hGRH q χ s hs (Or.inl hχ)
  have hs0 : s ^ 2 ≠ 0 := pow_ne_zero _ fun h => by rw [h, zero_re] at hs; linarith
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hd : DifferentiableAt ℂ (deriv (DirichletCharacter.LFunction χ)) s :=
    ((hL.analyticAt s).deriv).differentiableAt
  have h1 : DifferentiableAt ℂ (fun s => -(deriv (DirichletCharacter.LFunction χ) s *
      (DirichletCharacter.LFunction χ s)⁻¹) * (x : ℂ) ^ s * (s ^ 2)⁻¹) s :=
    ((hd.mul ((hL s).inv hLs)).neg.mul (differentiableAt_id.const_cpow (Or.inl hx0))).mul
      ((differentiableAt_id.pow 2).inv hs0)
  have heq : perronIntegrand χ x = fun s => -(deriv (DirichletCharacter.LFunction χ) s *
      (DirichletCharacter.LFunction χ s)⁻¹) * (x : ℂ) ^ s * (s ^ 2)⁻¹ := by
    ext s; simp only [perronIntegrand, div_eq_mul_inv]
  rw [heq]; exact h1

lemma norm_perronIntegrand_le (hGRH : DirichletLNonvanishingRightOfHalf) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {x : ℝ} (hx : 0 < x) {z : ℂ}
    (hz : 1 / 2 + δ ≤ z.re) :
    ‖perronIntegrand χ x z‖ ≤ 320 / δ ^ 2 * x ^ z.re *
      (40 * Real.log (2 * (q + 1)) * (1 + |z.im|) ^ (-(3 / 2 : ℝ))) := by
  have hL := norm_logDeriv_LFunction_le hGRH hδ hδ1 χ hχ hz
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hB : 1 ≤ Real.log (2 * (q + 1)) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have hmaj := log_mul_div_le (t := z.im) hB (by positivity)
  have hz2 : 1 / 4 + z.im ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith
  have hpos : 0 < 1 / 4 + z.im ^ 2 := by positivity
  unfold perronIntegrand
  rw [norm_div, norm_mul, norm_neg, norm_pow, norm_cpow_eq_rpow_re_of_pos hx]
  calc ‖deriv (DirichletCharacter.LFunction χ) z / DirichletCharacter.LFunction χ z‖ *
        x ^ z.re / ‖z‖ ^ 2
      ≤ (320 / δ ^ 2 * Real.log (2 * (q + 1) * (|z.im| + 4))) * x ^ z.re / (1 / 4 + z.im ^ 2) := by
        have hlog0 : 0 ≤ Real.log (2 * (q + 1) * (|z.im| + 4)) :=
          Real.log_nonneg (by nlinarith [abs_nonneg z.im])
        gcongr
    _ = 320 / δ ^ 2 * x ^ z.re *
          (Real.log (2 * (q + 1) * (|z.im| + 4)) / (1 / 4 + z.im ^ 2)) := by ring
    _ ≤ 320 / δ ^ 2 * x ^ z.re *
          (40 * Real.log (2 * (q + 1)) * (1 + |z.im|) ^ (-(3 / 2 : ℝ))) := by
        gcongr

/-! ### Perron's formula at `Re s = 2` -/

lemma re_two_add (t : ℝ) : (((2 : ℝ) : ℂ) + t * I).re = 2 := by
  rw [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_re, ofReal_im]; ring

lemma im_two_add (t : ℝ) : (((2 : ℝ) : ℂ) + t * I).im = t := by
  rw [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]; ring

lemma norm_two_add_sq (t : ℝ) : ‖((2 : ℝ) : ℂ) + t * I‖ ^ 2 = 4 + t ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, re_two_add, im_two_add]; ring

lemma two_add_sq_ne_zero (t : ℝ) : (((2 : ℝ) : ℂ) + t * I) ^ 2 ≠ 0 := by
  intro h
  have h2 : (((2 : ℝ) : ℂ) + t * I) = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
  have := re_two_add t
  rw [h2, zero_re] at this
  norm_num at this

lemma integrable_cpow_div_sq {y : ℝ} (hy : 0 < y) :
    Integrable fun t : ℝ => (y : ℂ) ^ (((2 : ℝ) : ℂ) + t * I) / (((2 : ℝ) : ℂ) + t * I) ^ 2 := by
  refine (integrable_inv_one_add_sq.const_mul (y ^ 2)).mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
    have h1 : Continuous fun t : ℝ => (y : ℂ) ^ (((2 : ℝ) : ℂ) + t * I) :=
      (by fun_prop : Continuous fun t : ℝ => ((2 : ℝ) : ℂ) + t * I).const_cpow (Or.inl hy0)
    have h2 : Continuous fun t : ℝ => ((((2 : ℝ) : ℂ) + t * I) ^ 2)⁻¹ :=
      Continuous.inv₀ (by fun_prop) two_add_sq_ne_zero
    simp only [div_eq_mul_inv]
    exact h1.mul h2
  · refine Eventually.of_forall fun t => ?_
    rw [norm_div, norm_pow, norm_cpow_eq_rpow_re_of_pos hy, re_two_add, norm_two_add_sq,
      Real.rpow_two, div_eq_mul_inv]
    gcongr
    norm_num

lemma neg_logDeriv_eq_LSeries (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    -(deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s) =
      LSeries ((fun n : ℕ => χ n) * fun n : ℕ => (Λ n : ℂ)) s := by
  rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    DirichletCharacter.LFunction_eq_LSeries χ hs,
    DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs, neg_div]

/-- **Perron's formula**: `(1/2π) ∫ Φ(2 + it) dt = ∑ₙ χ(n) Λ(n) log⁺(x/n)`. -/
theorem perron_formula (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0 < x) :
    (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, perronIntegrand χ x (((2 : ℝ) : ℂ) + t * I) =
      ∑' n : ℕ, χ n * (Λ n : ℂ) * ((max 0 (Real.log (x / n)) : ℝ) : ℂ) := by
  set f : ℕ → ℂ := (fun n : ℕ => χ n) * fun n : ℕ => (Λ n : ℂ) with hf
  set σ : ℝ → ℂ := fun t => ((2 : ℝ) : ℂ) + t * I with hσ
  have hσre : ∀ t, 1 < (σ t).re := fun t => by simp only [hσ, re_two_add]; norm_num
  set F : ℕ → ℝ → ℂ := fun n t => LSeries.term f (σ t) n * ((x : ℂ) ^ σ t / σ t ^ 2) with hF
  have hsumm : ∀ t, LSeriesSummable f (σ t) := fun t =>
    DirichletCharacter.LSeriesSummable_mul χ (ArithmeticFunction.LSeriesSummable_vonMangoldt (hσre t))
  -- pointwise expansion
  have hpt : ∀ t, perronIntegrand χ x (σ t) = ∑' n, F n t := by
    intro t
    simp only [hF]
    rw [tsum_mul_right, ← LSeries, ← neg_logDeriv_eq_LSeries χ (hσre t), perronIntegrand]
    ring
  -- each term
  have hterm : ∀ n : ℕ, 1 ≤ n → ∀ t, F n t =
      f n * ((x / n : ℝ) : ℂ) ^ σ t / σ t ^ 2 := by
    intro n hn t
    have hn0 : n ≠ 0 := by omega
    simp only [hF, LSeries.term_of_ne_zero hn0]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hsplit : (x : ℂ) ^ σ t = ((x / n : ℝ) : ℂ) ^ σ t * (n : ℂ) ^ σ t := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul_cpow (by positivity)]
      congr 1; push_cast; field_simp
    have hnc : (n : ℂ) ^ σ t ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]; push Not; intro h; exact absurd h (by exact_mod_cast hn0)
    rw [hsplit]; field_simp
  have hF0 : ∀ t, F 0 t = 0 := by intro t; simp [hF]
  have hint : ∀ n, Integrable (F n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [show F 0 = fun _ => 0 from funext hF0]; exact integrable_zero _ _ _
    · have hxn : 0 < x / n := div_pos hx (by exact_mod_cast hn)
      have := (integrable_cpow_div_sq hxn).const_mul (f n)
      refine this.congr (Eventually.of_forall fun t => ?_)
      simp only [hterm n hn t, hσ]; ring
  have hval : ∀ n, ∫ t, F n t = (2 * Real.pi : ℂ) * (f n * ((max 0 (Real.log (x / n)) : ℝ) : ℂ)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : ∫ t, F 0 t = 0 := by simp_rw [hF0]; exact integral_zero _ _
      rw [h0]; simp [hf]
    · have hxn : 0 < x / n := div_pos hx (by exact_mod_cast hn)
      have hP := perron_one_div_sq hxn
      set Iv := ∫ t : ℝ, ((x / n : ℝ) : ℂ) ^ (((2 : ℝ) : ℂ) + t * I) /
        (((2 : ℝ) : ℂ) + t * I) ^ 2 with hIv
      have : ∫ t, F n t = f n * ∫ t : ℝ,
          ((x / n : ℝ) : ℂ) ^ (((2 : ℝ) : ℂ) + t * I) / (((2 : ℝ) : ℂ) + t * I) ^ 2 := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only [hterm n hn t, hσ]; ring
      rw [this, ← hP, Complex.real_smul]
      have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
      have h2 : ((1 / (2 * Real.pi) : ℝ) : ℂ) * (2 * Real.pi) = 1 := by push_cast; field_simp
      linear_combination (-(f n * Iv)) * h2
  have hnormF : ∀ n t, ‖F n t‖ ≤ ‖LSeries.term f 2 n‖ * x ^ 2 * (1 + t ^ 2)⁻¹ := by
    intro n t
    simp only [hF]
    rw [norm_mul, norm_div, norm_pow, norm_cpow_eq_rpow_re_of_pos hx]
    have h1 : ‖LSeries.term f (σ t) n‖ = ‖LSeries.term f 2 n‖ := by
      simp only [LSeries.norm_term_eq, hσ, re_two_add]; norm_num
    rw [h1]
    simp only [hσ, re_two_add, norm_two_add_sq, Real.rpow_two]
    rw [mul_assoc, div_eq_mul_inv]
    gcongr
    linarith
  have hsum : Summable fun n => ∫ t, ‖F n t‖ := by
    have hs2 : Summable fun n => ‖LSeries.term f 2 n‖ :=
      (DirichletCharacter.LSeriesSummable_mul χ
        (ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num))).norm
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg _) (fun n => ?_)
      ((hs2.mul_right (x ^ 2)).mul_right (∫ t : ℝ, (1 + t ^ 2)⁻¹))
    rw [← integral_const_mul]
    refine integral_mono (hint n).norm (integrable_inv_one_add_sq.const_mul _) fun t => ?_
    simpa [mul_assoc] using hnormF n t
  have hfub := integral_tsum_of_summable_integral_norm hint hsum
  have hlhs : ∫ t : ℝ, perronIntegrand χ x (((2 : ℝ) : ℂ) + t * I) = ∫ t, ∑' n, F n t :=
    integral_congr_ae (Eventually.of_forall fun t => hpt t)
  rw [hlhs, ← hfub]
  simp_rw [hval]
  rw [tsum_mul_left, Complex.real_smul, ← mul_assoc]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show ((1 / (2 * Real.pi) : ℝ) : ℂ) * (2 * Real.pi) = 1 by push_cast; field_simp, one_mul]
  simp [hf]

/-! ### Moving the line of integration and the final bound -/

lemma re_line (σ t : ℝ) : ((σ : ℂ) + t * I).re = σ := by
  rw [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_re, ofReal_im]; ring

lemma im_line (σ t : ℝ) : ((σ : ℂ) + t * I).im = t := by
  rw [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]; ring

lemma continuous_perronIntegrand_line (hGRH : DirichletLNonvanishingRightOfHalf)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {x : ℝ} (hx : 0 < x) {σ : ℝ} (hσ : 1 / 2 < σ) :
    Continuous fun t : ℝ => perronIntegrand χ x ((σ : ℂ) + t * I) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hre : 1 / 2 < ((σ : ℂ) + t * I).re := by rw [re_line]; exact hσ
  have hc : ContinuousAt (fun t : ℝ => (σ : ℂ) + t * I) t := by fun_prop
  exact ContinuousAt.comp (g := perronIntegrand χ x) (f := fun t : ℝ => (σ : ℂ) + t * I)
    (differentiableAt_perronIntegrand hGRH χ hχ hx hre).continuousAt hc

/-- **Explicit-formula bound under GRH.** For `0 < δ ≤ 1` there is `C` such that for all
nontrivial `χ` mod `q` and `x ≥ 1`:
`‖∑ₙ χ(n) Λ(n) log⁺(x/n)‖ ≤ C x^(1/2+δ) log (2(q+1))`. -/
theorem norm_sum_twist_vonMangoldt_le (hGRH : DirichletLNonvanishingRightOfHalf) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ x : ℝ, 1 ≤ x →
      ‖∑' n : ℕ, χ n * (Λ n : ℂ) * ((max 0 (Real.log (x / n)) : ℝ) : ℂ)‖ ≤
        C * x ^ (1 / 2 + δ) * Real.log (2 * (q + 1)) := by
  set I0 := ∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ)) with hI0
  refine ⟨1 / (2 * Real.pi) * (320 / δ ^ 2 * (40 * I0)), ?_⟩
  intro q _ χ hχ x hx
  have hx0 : 0 < x := by linarith
  set σ1 : ℝ := 1 / 2 + δ with hσ1
  set B := Real.log (2 * (q + 1)) with hB
  set Φ := perronIntegrand χ x with hΦ
  have hbound : ∀ z : ℂ, σ1 ≤ z.re → z.re ≤ 2 →
      ‖Φ z‖ ≤ 320 / δ ^ 2 * x ^ (2 : ℝ) * (40 * B * (1 + |z.im|) ^ (-(3 / 2 : ℝ))) := by
    intro z h1 h2
    refine (norm_perronIntegrand_le hGRH hδ hδ1 χ hχ hx0 h1).trans ?_
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
    have hB0 : 0 ≤ B := Real.log_nonneg (by linarith)
    gcongr
  have hintline : ∀ σ : ℝ, σ1 ≤ σ → σ ≤ 2 → Integrable fun t : ℝ => Φ ((σ : ℂ) + t * I) := by
    intro σ h1 h2
    refine ((integrable_majorant.const_mul (40 * B)).const_mul
      (320 / δ ^ 2 * x ^ (2 : ℝ))).mono' ?_ ?_
    · exact (continuous_perronIntegrand_line hGRH χ hχ hx0 (by linarith)).aestronglyMeasurable
    · refine Eventually.of_forall fun t => ?_
      have := hbound ((σ : ℂ) + t * I) (by rw [re_line]; exact h1) (by rw [re_line]; exact h2)
      rwa [im_line] at this
  have hg : Tendsto (fun T : ℝ => 320 / δ ^ 2 * x ^ (2 : ℝ) * (40 * B * (1 + T) ^ (-(3 / 2 : ℝ))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => (1 + T) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
    simpa using (h1.const_mul (40 * B)).const_mul (320 / δ ^ 2 * x ^ (2 : ℝ))
  have hshift := integral_vertical_eq_of_strip (f := Φ) (a := σ1) (b := 2) (by linarith)
    (fun z hz => (differentiableAt_perronIntegrand hGRH χ hχ hx0
      (by linarith [hz.1])).differentiableWithinAt) hg
    (fun z h1 h2 => hbound z h1 h2) (hintline σ1 le_rfl (by linarith)) (hintline 2 (by linarith) le_rfl)
  rw [← perron_formula χ hx0, ← hshift, norm_smul,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))]
  have hI : ‖∫ t : ℝ, Φ ((σ1 : ℂ) + t * I)‖ ≤
      ∫ t : ℝ, 320 / δ ^ 2 * x ^ σ1 * (40 * B * (1 + |t|) ^ (-(3 / 2 : ℝ))) := by
    refine norm_integral_le_of_norm_le
      ((integrable_majorant.const_mul (40 * B)).const_mul _) (Eventually.of_forall fun t => ?_)
    have := norm_perronIntegrand_le hGRH hδ hδ1 χ hχ hx0 (z := (σ1 : ℂ) + t * I)
      (by rw [re_line])
    rwa [re_line, im_line] at this
  rw [integral_const_mul, integral_const_mul, ← hI0] at hI
  calc 1 / (2 * Real.pi) * ‖∫ t : ℝ, Φ ((σ1 : ℂ) + t * I)‖
      ≤ 1 / (2 * Real.pi) * (320 / δ ^ 2 * x ^ σ1 * (40 * B * I0)) := by gcongr
    _ = 1 / (2 * Real.pi) * (320 / δ ^ 2 * (40 * I0)) * x ^ (1 / 2 + δ) * B := by
        rw [hσ1]; ring

end GRHConsequences
