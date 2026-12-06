/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import GRHConsequences.Explicit

/-!
# Small character non-residues under GRH

**Main theorem** (`exists_nonresidue_le`). Assume GRH for Dirichlet L-functions. For every
`ε > 0` there is a constant `C` such that every nontrivial Dirichlet character `χ` modulo `q`
takes a value `≠ 1` at some `n ≤ C (log (q+1))^(2+ε)` coprime to `q`.

This is the classical theorem of Ankeny (1952) up to the `ε`. Together with the formal proof of
GRH for Dirichlet L-functions (Alpöge, 2026) it becomes unconditional; see `Unconditional.lean`.

Proof: if `χ(n) = 1` for all coprime `n ≤ y`, then `∑ χ(n) Λ(n) log⁺(y/n)` is at least
`θ(y/3) - log q ≫ y` (prime number theorem), but by `Explicit.lean` it is `≪ y^(1/2+δ) log q`.
-/

open Complex Finset Filter Topology ArithmeticFunction

namespace GRHConsequences

variable {q : ℕ} [NeZero q]

lemma sum_log_primeFactors_le (q : ℕ) [NeZero q] :
    ∑ p ∈ q.primeFactors, Real.log p ≤ Real.log q := by
  rw [← Real.log_prod (fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  have hdvd := Nat.prod_primeFactors_dvd q
  have hle : ∏ p ∈ q.primeFactors, p ≤ q := Nat.le_of_dvd (NeZero.pos q) hdvd
  have hpos : (0 : ℝ) < ∏ p ∈ q.primeFactors, (p : ℝ) := by
    refine prod_pos fun p hp => ?_
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  refine Real.log_le_log hpos ?_
  have := (Nat.cast_le (α := ℝ)).mpr hle
  push_cast at this
  exact this

/-- If `χ(n) = 1` for every `n ≤ x` coprime to `q`, the weighted sum is at least
`θ(x/3) - log q`. -/
lemma sum_lower_bound (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 1 ≤ x)
    (H : ∀ n : ℕ, 0 < n → (n : ℝ) ≤ x → n.Coprime q → χ n = 1) :
    Chebyshev.theta (x / 3) - Real.log q ≤
      ‖∑' n : ℕ, χ n * (Λ n : ℂ) * ((max 0 (Real.log (x / n)) : ℝ) : ℂ)‖ := by
  set t : ℕ → ℝ := fun n => if n.Coprime q then Λ n * max 0 (Real.log (x / n)) else 0 with ht
  have hT : ∀ n : ℕ, χ n * (Λ n : ℂ) * ((max 0 (Real.log (x / n)) : ℝ) : ℂ) = (t n : ℂ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [t]
    by_cases hnx : (n : ℝ) ≤ x
    · by_cases hc : n.Coprime q
      · rw [H n hn hnx hc, one_mul]
        simp only [t, if_pos hc]
        push_cast; ring
      · have h0 : χ n = 0 := χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime])
        simp [t, hc, h0]
    · push Not at hnx
      have hlog : Real.log (x / n) ≤ 0 := by
        apply Real.log_nonpos (by positivity)
        rw [div_le_one (by positivity)]; exact hnx.le
      have : max 0 (Real.log (x / n)) = 0 := max_eq_left hlog
      simp [t, this]
  have ht0 : ∀ n, 0 ≤ t n := by
    intro n; simp only [t]
    split_ifs
    · exact mul_nonneg vonMangoldt_nonneg (le_max_left _ _)
    · exact le_rfl
  set N := ⌊x⌋₊
  have htsupp : ∀ n ∉ range (N + 1), t n = 0 := by
    intro n hn
    rw [mem_range, not_lt] at hn
    have hnx : x < n := by
      have := Nat.lt_floor_add_one x
      have h2 : ((N + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      push_cast at h2; linarith
    have hlog : Real.log (x / n) ≤ 0 := by
      apply Real.log_nonpos (by positivity)
      rw [div_le_one (by linarith)]; exact hnx.le
    simp [t, max_eq_left hlog]
  have hsum : ∑' n : ℕ, χ n * (Λ n : ℂ) * ((max 0 (Real.log (x / n)) : ℝ) : ℂ) =
      ((∑ n ∈ range (N + 1), t n : ℝ) : ℂ) := by
    simp_rw [hT]
    rw [tsum_eq_sum (s := range (N + 1)) (fun n hn => by rw [htsupp n hn]; simp)]
    push_cast; rfl
  rw [hsum, Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun n _ => ht0 n)]
  -- primes up to `x/3` coprime to `q`
  set P := (Nat.primesLE ⌊x / 3⌋₊).filter (fun p => p.Coprime q) with hP
  have hθ : Chebyshev.theta (x / 3) - Real.log q ≤ ∑ p ∈ P, Real.log p := by
    rw [Chebyshev.theta_eq_sum_primesLE, ← sum_filter_add_sum_filter_not _ (fun p => p.Coprime q)]
    have : ∑ p ∈ (Nat.primesLE ⌊x / 3⌋₊).filter (fun p => ¬ p.Coprime q), Real.log p ≤
        Real.log q := by
      refine le_trans ?_ (sum_log_primeFactors_le q)
      refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => Real.log_natCast_nonneg p
      intro p hp
      rw [mem_filter, Nat.mem_primesLE] at hp
      rw [Nat.mem_primeFactors]
      refine ⟨hp.1.2, ?_, NeZero.ne q⟩
      by_contra h
      exact hp.2 ((Nat.Prime.coprime_iff_not_dvd hp.1.2).mpr h)
    linarith
  have hPt : ∀ p ∈ P, Real.log p ≤ t p := by
    intro p hp
    rw [hP, mem_filter, Nat.mem_primesLE] at hp
    obtain ⟨⟨hple, hprime⟩, hcop⟩ := hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hpx : (p : ℝ) ≤ x / 3 := by
      have := Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ x / 3) |>.mp hple
      exact this
    have hlog1 : 1 ≤ Real.log (x / p) := by
      have h3 : (3 : ℝ) ≤ x / p := by rw [le_div_iff₀ hp0]; linarith
      have : Real.log 3 ≤ Real.log (x / p) := Real.log_le_log (by norm_num) h3
      have hl3 : (1 : ℝ) < Real.log 3 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        linarith [Real.exp_one_lt_d9]
      linarith
    simp only [t, if_pos hcop, vonMangoldt_apply_prime hprime]
    have hlp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    calc Real.log p = Real.log p * 1 := by ring
      _ ≤ Real.log p * max 0 (Real.log (x / p)) := by
          gcongr; exact hlog1.trans (le_max_right _ _)
  have hsub : P ⊆ range (N + 1) := by
    intro p hp
    rw [hP, mem_filter, Nat.mem_primesLE] at hp
    rw [mem_range, Nat.lt_succ_iff]
    calc p ≤ ⌊x / 3⌋₊ := hp.1.1
      _ ≤ N := Nat.floor_le_floor (by linarith)
  calc Chebyshev.theta (x / 3) - Real.log q ≤ ∑ p ∈ P, Real.log p := hθ
    _ ≤ ∑ p ∈ P, t p := sum_le_sum hPt
    _ ≤ ∑ n ∈ range (N + 1), t n := sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => ht0 n

/-- **Main theorem (Ankeny-type bound under GRH).** -/
theorem exists_nonresidue_le (hGRH : DirichletLNonvanishingRightOfHalf) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∃ n : ℕ, 0 < n ∧ n.Coprime q ∧ χ n ≠ 1 ∧ (n : ℝ) ≤ C * Real.log (q + 1) ^ (2 + ε) := by
  set δ : ℝ := 1 / 2 - 1 / (2 + ε) with hδ
  have h2ε : 0 < 2 + ε := by linarith
  have hδ0 : 0 < δ := by
    rw [hδ, sub_pos, div_lt_div_iff₀ h2ε (by norm_num)]; linarith
  have hδ1 : δ ≤ 1 := by
    have : 0 < 1 / (2 + ε) := by positivity
    linarith
  have hexp : (1 / 2 - δ) * (2 + ε) = 1 := by rw [hδ]; field_simp; ring
  obtain ⟨C, hC⟩ := norm_sum_twist_vonMangoldt_le hGRH hδ0 hδ1
  obtain ⟨T0, hT0⟩ : ∃ T0 : ℝ, ∀ t ≥ T0, t / 2 ≤ Chebyshev.theta t := by
    have := Chebyshev.tendsto_theta_div_atTop.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    obtain ⟨T, hT⟩ := (this.and (eventually_gt_atTop 0)).exists_forall_of_atTop
    refine ⟨T, fun t ht => ?_⟩
    obtain ⟨h1, h2⟩ := hT t ht
    rw [lt_div_iff₀ h2] at h1; linarith
  set X0 : ℝ := max (3 * T0) 1 with hX0
  set A : ℝ := |C| + 1 with hA
  set K : ℝ := (6 * A) ^ (2 + ε) with hK
  refine ⟨(X0 + 1 + K) * 2 ^ (2 + ε), ?_⟩
  intro q _ χ hχ
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  set L : ℝ := Real.log (2 * (q + 1)) with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by positivity)]; linarith [Real.exp_one_lt_d9]
  have hLpow : 1 ≤ L ^ (2 + ε) := Real.one_le_rpow hL1 h2ε.le
  have hK0 : 0 ≤ K := by positivity
  set y : ℝ := X0 + 1 + K * L ^ (2 + ε) with hy
  have hX01 : 1 ≤ X0 := le_max_right _ _
  have hy1 : 1 ≤ y := by nlinarith
  have key : ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ y ∧ n.Coprime q ∧ χ n ≠ 1 := by
    by_contra hcon
    push Not at hcon
    have hlow := sum_lower_bound χ hy1 (fun n hn hny hc => hcon n hn hny hc)
    have hup := hC q χ hχ y hy1
    have hθ : y / 6 ≤ Chebyshev.theta (y / 3) := by
      have : T0 ≤ y / 3 := by
        have : 3 * T0 ≤ X0 := le_max_left _ _
        have hKL : 0 ≤ K * L ^ (2 + ε) := by positivity
        linarith
      have := hT0 (y / 3) this; linarith
    have hlogq : Real.log q ≤ L := Real.log_le_log (by positivity) (by linarith)
    have hy0 : 0 < y := by linarith
    have hypos : 0 < y ^ (1 / 2 + δ) := Real.rpow_pos_of_pos hy0 _
    have hyge : 1 ≤ y ^ (1 / 2 + δ) := Real.one_le_rpow hy1 (by linarith)
    have h1 : y / 6 ≤ A * y ^ (1 / 2 + δ) * L := by
      have hCabs : C * y ^ (1 / 2 + δ) * L ≤ |C| * y ^ (1 / 2 + δ) * L := by
        gcongr; exact le_abs_self C
      have : L ≤ y ^ (1 / 2 + δ) * L := by nlinarith
      nlinarith
    have h2 : y ^ (1 / 2 - δ) ≤ 6 * A * L := by
      have hsplit : y = y ^ (1 / 2 - δ) * y ^ (1 / 2 + δ) := by
        rw [← Real.rpow_add hy0]; norm_num
      have : y ^ (1 / 2 - δ) * y ^ (1 / 2 + δ) ≤ (6 * A * L) * y ^ (1 / 2 + δ) := by
        rw [← hsplit]; nlinarith
      exact le_of_mul_le_mul_right this hypos
    have h3 : y ≤ K * L ^ (2 + ε) := by
      have hyeq : y = (y ^ (1 / 2 - δ)) ^ (2 + ε) := by
        rw [← Real.rpow_mul hy0.le, hexp, Real.rpow_one]
      rw [hyeq, hK, ← Real.mul_rpow (by positivity) (by linarith)]
      exact Real.rpow_le_rpow (by positivity) h2 h2ε.le
    linarith
  obtain ⟨n, hn0, hny, hcop, hχn⟩ := key
  refine ⟨n, hn0, hcop, hχn, hny.trans ?_⟩
  have hlogq1 : 0 < Real.log (q + 1) := Real.log_pos (by linarith)
  have hL2 : L ≤ 2 * Real.log (q + 1) := by
    rw [hL, Real.log_mul (by norm_num) (by positivity)]
    have : Real.log 2 ≤ Real.log (q + 1) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hLp : L ^ (2 + ε) ≤ 2 ^ (2 + ε) * Real.log (q + 1) ^ (2 + ε) := by
    rw [← Real.mul_rpow (by norm_num) hlogq1.le]
    exact Real.rpow_le_rpow (by linarith) hL2 h2ε.le
  have hX0' : 0 ≤ X0 + 1 := by linarith
  calc y = X0 + 1 + K * L ^ (2 + ε) := rfl
    _ ≤ (X0 + 1) * L ^ (2 + ε) + K * L ^ (2 + ε) := by nlinarith
    _ = (X0 + 1 + K) * L ^ (2 + ε) := by ring
    _ ≤ (X0 + 1 + K) * (2 ^ (2 + ε) * Real.log (q + 1) ^ (2 + ε)) := by gcongr
    _ = (X0 + 1 + K) * 2 ^ (2 + ε) * Real.log (q + 1) ^ (2 + ε) := by ring

end GRHConsequences
