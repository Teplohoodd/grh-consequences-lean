/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import GRHConsequences.LBound

/-!
# GRH implies a logarithmic bound for `L'/L(χ, s)` on `Re s ≥ 1/2 + δ`

Assuming GRH for Dirichlet L-functions (in the form `DirichletLNonvanishingRightOfHalf`, which is
literally the statement proved in Alpöge's Lean formalization), we prove: for `0 < δ ≤ 1`, every
nontrivial Dirichlet character `χ` mod `q` and every `s` with `Re s ≥ 1/2 + δ`,

  `‖L'(χ, s) / L(χ, s)‖ ≤ 320 / δ² * log (2 (q + 1) (|Im s| + 4))`.

The proof: `L` has a holomorphic logarithm on a disc to the right of `Re s = 1/2`; its real part
`log |L|` is bounded above by the polynomial bound of `LBound.lean`; Borel–Carathéodory bounds the
logarithm itself and Cauchy's estimate bounds its derivative `L'/L`.
-/

open Complex Metric Set Filter Topology

namespace GRHConsequences

/-- **GRH for Dirichlet L-functions**: `L(χ, s) ≠ 0` for `Re s > 1/2` (except at the pole).
This is word for word the statement `DirichletLNonvanishingRightOfHalf` of `Statements.lean` in
the Lean formalization of Alpöge's proof (https://github.com/leanprover-community/riemann-hypothesis). -/
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

/-! ### A holomorphic logarithm on a disc -/

lemma exists_log_on_ball {g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hd : DifferentiableOn ℂ g (ball c R)) (hne : ∀ z ∈ ball c R, g z ≠ 0) :
    ∃ f : ℂ → ℂ, f c = log (g c) ∧ (∀ z ∈ ball c R, HasDerivAt f (deriv g z / g z) z) ∧
      ∀ z ∈ ball c R, exp (f z) = g z := by
  have hdd : DifferentiableOn ℂ (deriv g) (ball c R) := hd.deriv isOpen_ball
  have hh : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball c R) := hdd.div hd hne
  obtain ⟨f, hfc, hf⟩ := hh.isExactOn_ball.with_val_at c (log (g c))
  refine ⟨f, hfc, hf, fun z hz => ?_⟩
  have hc : c ∈ ball c R := mem_ball_self (pos_of_mem_ball hz)
  set φ : ℂ → ℂ := fun z => g z * exp (-f z) with hφ
  have hφd : ∀ z ∈ ball c R, HasDerivAt φ 0 z := by
    intro z hz
    have hg : HasDerivAt g (deriv g z) z :=
      (hd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have he : HasDerivAt (fun z => exp (-f z)) (exp (-f z) * (-(deriv g z / g z))) z :=
      (hf z hz).neg.cexp
    convert hg.mul he using 1
    field_simp [hne z hz]
    ring
  have hconst : φ z = φ c :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected
      (fun w hw => (hφd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hφd w hw).deriv) hz hc
  have hφc : φ c = 1 := by
    simp only [hφ, hfc, exp_neg, exp_log (hne c hc)]
    exact mul_inv_cancel₀ (hne c hc)
  have h1 : φ z = 1 := hconst.trans hφc
  simp only [hφ, exp_neg] at h1
  exact ((mul_inv_eq_one₀ (exp_ne_zero (f z))).mp h1).symm

/-! ### Borel–Carathéodory + Cauchy -/

/-- A bound for the logarithmic derivative of a zero-free holomorphic function on a disc, in terms
of an upper bound for `log |g|` on the disc and the size of `log g` at the centre. -/
lemma norm_logDeriv_le_of_ball {g : ℂ → ℂ} {c z₀ : ℂ} {R r ρ M K : ℝ}
    (hd : DifferentiableOn ℂ g (ball c R)) (hne : ∀ z ∈ ball c R, g z ≠ 0)
    (hM : 0 < M) (hgM : ∀ z ∈ ball c R, Real.log ‖g z‖ ≤ M)
    (hK : ‖log (g c)‖ ≤ K) (hρ : 0 < ρ) (hz₀ : ‖z₀ - c‖ + ρ ≤ r) (hrR : r < R) :
    ‖deriv g z₀ / g z₀‖ ≤ (2 * M * r / (R - r) + K * (R + r) / (R - r)) / ρ := by
  obtain ⟨f, hfc, hf, hexp⟩ := exists_log_on_ball hd hne
  have hr0 : 0 < r := by linarith [norm_nonneg (z₀ - c)]
  have hR : 0 < R := by linarith
  set B := 2 * M * r / (R - r) + K * (R + r) / (R - r) with hB
  have hfB : ∀ z ∈ closedBall c r, ‖f z‖ ≤ B := by
    intro z hz
    have hzc : ‖z - c‖ ≤ r := by simpa [dist_eq_norm] using hz
    let F : ℂ → ℂ := fun w => f (c + w)
    have hmem : ∀ w ∈ ball (0 : ℂ) R, c + w ∈ ball c R := by
      intro w hw; simpa [mem_ball, dist_eq_norm] using hw
    have hFd : DifferentiableOn ℂ F (ball 0 R) := by
      intro w hw
      exact ((hf _ (hmem w hw)).differentiableAt.comp w
        ((differentiableAt_const c).add differentiableAt_id)).differentiableWithinAt
    have hFre : MapsTo F (ball 0 R) {w | w.re ≤ M} := by
      intro w hw
      show (f (c + w)).re ≤ M
      have : (f (c + w)).re = Real.log ‖g (c + w)‖ := by
        rw [← hexp _ (hmem w hw), norm_exp, Real.log_exp]
      rw [this]; exact hgM _ (hmem w hw)
    have hw : z - c ∈ ball (0 : ℂ) R := by
      simpa [mem_ball, dist_eq_norm] using (lt_of_le_of_lt hzc hrR)
    have hbc := borelCaratheodory hM hFd hFre hR hw
    simp only [F, add_sub_cancel, add_zero] at hbc
    rw [hfc] at hbc
    have hRz : 0 < R - ‖z - c‖ := by linarith
    have hRr : 0 < R - r := by linarith
    calc ‖f z‖ ≤ 2 * M * ‖z - c‖ / (R - ‖z - c‖) + ‖log (g c)‖ * (R + ‖z - c‖) / (R - ‖z - c‖) :=
          hbc
      _ ≤ 2 * M * r / (R - r) + K * (R + r) / (R - r) := by
          have hK0 : 0 ≤ K := (norm_nonneg _).trans hK
          apply add_le_add
          · gcongr
          · gcongr
  have hz₀mem : z₀ ∈ ball c R := by
    rw [mem_ball, dist_eq_norm]; linarith
  have hsub : closedBall z₀ ρ ⊆ closedBall c r := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz ⊢
    calc ‖z - c‖ = ‖(z - z₀) + (z₀ - c)‖ := by ring_nf
      _ ≤ ‖z - z₀‖ + ‖z₀ - c‖ := norm_add_le _ _
      _ ≤ r := by linarith
  have hfdiff : DifferentiableOn ℂ f (ball c R) :=
    fun z hz => (hf z hz).differentiableAt.differentiableWithinAt
  rw [← (hf z₀ hz₀mem).deriv]
  refine norm_deriv_le_of_forall_mem_sphere_norm_le hρ ?_ ?_
  · exact hfdiff.diffContOnCl_ball (hsub.trans (closedBall_subset_ball hrR))
  · intro z hz
    exact hfB z (hsub (sphere_subset_closedBall hz))

/-! ### Bounds for `L(χ, s)` on `Re s ≥ 2` -/

variable {q : ℕ} [NeZero q]

lemma norm_LFunction_le_two (ψ : DirichletCharacter ℂ q) {s : ℂ} (hs : 2 ≤ s.re) :
    ‖DirichletCharacter.LFunction ψ s‖ ≤ 2 := by
  rw [DirichletCharacter.LFunction_eq_LSeries ψ (by linarith)]
  have hbound : ∀ n : ℕ, ‖LSeries.term (fun n => ψ n) s n‖ ≤ 1 / (n : ℝ) ^ 2 := by
    intro n
    rw [LSeries.norm_term_eq]
    split_ifs with hn
    · positivity
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have h1 : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le hn1 hs
      rw [Real.rpow_two] at h1
      calc ‖ψ n‖ / (n : ℝ) ^ s.re ≤ 1 / (n : ℝ) ^ s.re := by
            gcongr; exact DirichletCharacter.norm_le_one ψ n
        _ ≤ 1 / (n : ℝ) ^ 2 := by gcongr
  have hsum2 : Summable fun n : ℕ => 1 / (n : ℝ) ^ 2 := Real.summable_one_div_nat_pow.mpr one_lt_two
  have hsum : Summable fun n => ‖LSeries.term (fun n => ψ n) s n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hsum2
  calc ‖LSeries (fun n => ψ n) s‖ ≤ ∑' n, ‖LSeries.term (fun n => ψ n) s n‖ :=
        norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ 2 := Summable.tsum_le_tsum hbound hsum hsum2
    _ = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq
    _ ≤ 2 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]

lemma half_le_norm_LFunction (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 2 ≤ s.re) :
    1 / 2 ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  have h := DirichletCharacter.norm_LFunction_product_ge_one (χ := χ) (x := s.re - 1)
    (by linarith) s.im
  have hs' : (1 + ((s.re - 1 : ℝ) : ℂ) + I * s.im : ℂ) = s := by
    apply Complex.ext <;> simp
  rw [hs'] at h
  rw [norm_mul, norm_mul, norm_pow, norm_pow] at h
  have h0 : ‖DirichletCharacter.LFunctionTrivChar q (1 + ((s.re - 1 : ℝ) : ℂ))‖ ≤ 2 :=
    norm_LFunction_le_two 1 (by simpa using hs)
  have h2 : ‖DirichletCharacter.LFunction (χ ^ 2) (1 + ((s.re - 1 : ℝ) : ℂ) + 2 * I * s.im)‖ ≤ 2 :=
    norm_LFunction_le_two _ (by simp; linarith)
  by_contra hlt
  push Not at hlt
  have h4 : ‖DirichletCharacter.LFunction χ s‖ ^ 4 < (1 / 2) ^ 4 :=
    pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)
  have : ‖DirichletCharacter.LFunctionTrivChar q (1 + ((s.re - 1 : ℝ) : ℂ))‖ ^ 3 *
      ‖DirichletCharacter.LFunction χ s‖ ^ 4 *
      ‖DirichletCharacter.LFunction (χ ^ 2) (1 + ((s.re - 1 : ℝ) : ℂ) + 2 * I * s.im)‖ < 1 := by
    have ha : ‖DirichletCharacter.LFunctionTrivChar q (1 + ((s.re - 1 : ℝ) : ℂ))‖ ^ 3 ≤ 2 ^ 3 :=
      pow_le_pow_left₀ (norm_nonneg _) h0 3
    calc _ ≤ 2 ^ 3 * ‖DirichletCharacter.LFunction χ s‖ ^ 4 * 2 := by gcongr
      _ < 2 ^ 3 * (1 / 2) ^ 4 * 2 := by gcongr
      _ = 1 := by norm_num
  linarith

lemma norm_log_LFunction_le (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 2 ≤ s.re) :
    ‖log (DirichletCharacter.LFunction χ s)‖ ≤ 4 := by
  set z := DirichletCharacter.LFunction χ s
  have hlo := half_le_norm_LFunction χ hs
  have hhi := norm_LFunction_le_two χ hs
  have hz0 : 0 < ‖z‖ := by linarith
  have hre : |Real.log ‖z‖| ≤ Real.log 2 := by
    rw [abs_le]
    constructor
    · have : Real.log (1 / 2) ≤ Real.log ‖z‖ := Real.log_le_log (by norm_num) hlo
      rw [one_div, Real.log_inv] at this; linarith
    · exact Real.log_le_log hz0 hhi
  calc ‖log z‖ ≤ |(log z).re| + |(log z).im| := Complex.norm_le_abs_re_add_abs_im _
    _ = |Real.log ‖z‖| + |arg z| := by rw [log_re, log_im]
    _ ≤ Real.log 2 + Real.pi := add_le_add hre (abs_arg_le_pi z)
    _ ≤ 4 := by linarith [Real.log_two_lt_d9, Real.pi_lt_d2]

/-! ### The main estimate -/

/-- **GRH ⇒ `L'/L(χ, s) ≪ δ⁻² log (q (|t| + 4))` on `Re s ≥ 1/2 + δ`.** -/
theorem norm_logDeriv_LFunction_le (hGRH : DirichletLNonvanishingRightOfHalf) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 1 / 2 + δ ≤ s.re) :
    ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
      320 / δ ^ 2 * Real.log (2 * (q + 1) * (|s.im| + 4)) := by
  set L := DirichletCharacter.LFunction χ
  set c : ℂ := s + 3 / 2
  set R : ℝ := 3 / 2 + δ / 2
  set r : ℝ := 3 / 2 + δ / 4
  set ρ : ℝ := δ / 4
  set M : ℝ := Real.log (2 * (q + 1) * (|s.im| + 4))
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hM1 : 1 ≤ M := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : Real.exp 1 < 3 := Real.exp_one_lt_three
    nlinarith [abs_nonneg s.im]
  -- points of the disc lie in `Re w > 1/2`
  have hball : ∀ w ∈ ball c R, 1 / 2 + δ / 2 < w.re ∧ |w.im| ≤ |s.im| + 2 := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    simp only [c, R] at hw
    have h1 := abs_re_le_norm (w - c)
    have h2 := abs_im_le_norm (w - c)
    simp only [c, sub_re, add_re, sub_im, add_im] at h1 h2
    norm_num at h1 h2
    constructor
    · rw [abs_le] at h1; linarith [h1.1]
    · have := abs_sub_abs_le_abs_sub w.im s.im
      linarith
  have hd : DifferentiableOn ℂ L (ball c R) :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
  have hne : ∀ w ∈ ball c R, L w ≠ 0 := fun w hw =>
    hGRH q χ w (by linarith [(hball w hw).1]) (Or.inl hχ)
  have hgM : ∀ w ∈ ball c R, Real.log ‖L w‖ ≤ M := by
    intro w hw
    obtain ⟨hre, him⟩ := hball w hw
    have hre0 : 0 < w.re := by linarith
    have hL := norm_LFunction_le χ hχ hre0
    have hpos : 0 < ‖L w‖ := norm_pos_iff.mpr (hne w hw)
    refine (Real.log_le_log hpos (hL.trans ?_))
    rw [div_le_iff₀ hre0]
    have hw' : ‖w‖ ≤ w.re + |w.im| := by
      have := Complex.norm_le_abs_re_add_abs_im w
      rwa [abs_of_pos hre0] at this
    have : ‖w‖ ≤ 2 * (|s.im| + 4) * w.re := by nlinarith [abs_nonneg s.im]
    calc ((q : ℝ) + 1) * ‖w‖ ≤ (q + 1) * (2 * (|s.im| + 4) * w.re) := by gcongr
      _ = 2 * (q + 1) * (|s.im| + 4) * w.re := by ring
  have hK : ‖log (L c)‖ ≤ 4 := norm_log_LFunction_le χ (by simp [c]; linarith)
  have hz₀ : ‖s - c‖ + ρ ≤ r := by
    simp only [c, ρ, r]
    have : s - (s + 3 / 2) = -(3 / 2 : ℂ) := by ring
    rw [this, norm_neg]
    norm_num
  have hrR : r < R := by simp only [r, R]; linarith
  have key := norm_logDeriv_le_of_ball hd hne (by linarith) hgM hK (by positivity : 0 < ρ) hz₀ hrR
  refine key.trans ?_
  have hRr : R - r = δ / 4 := by simp only [R, r]; ring
  rw [hRr]
  have hr2 : r ≤ 2 := by simp only [r]; linarith
  have hRr2 : R + r ≤ 4 := by simp only [R, r]; linarith
  have hr0 : 0 ≤ r := by simp only [r]; positivity
  have eq1 : (2 * M * r / (δ / 4) + 4 * (R + r) / (δ / 4)) / ρ =
      (32 * M * r + 64 * (R + r)) / δ ^ 2 := by
    simp only [ρ]; field_simp; ring
  rw [eq1, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
  nlinarith

end GRHConsequences
