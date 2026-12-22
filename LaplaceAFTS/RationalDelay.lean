import LaplaceAFTS.Delay
import LaplaceAFTS.RationalInversion
import LaplaceRevisited.Shift

/-! Definition 2.1 for a strictly proper rational transform supplied in partial fractions.
The forward exponential from the activation point is a polynomial in the spectral
parameter. Its coefficients give the residues, including at nonregressive poles. -/

namespace LaplaceRevisited.AFTS
open Set
noncomputable section

variable {T : TimeScale} {s τ t d H c : ℝ} {z : ℂ} {ι : Type*}

/-- Graininess at successive forward jumps starting at the activation point. -/
def stepFrom (T : TimeScale) (s : ℝ) (n : ℕ) : ℝ := T.μ (T.σ^[n] s)

private theorem iterate_mem (hs : s ∈ T) (n : ℕ) : T.σ^[n] s ∈ T := by
  induction n with
  | zero => exact hs
  | succ n ih => rw [Function.iterate_succ_apply']; exact T.sigma_mem ih

private theorem iterate_node (T : TimeScale) (j n : ℕ) :
    T.σ^[n] (node T j) = node T (j+n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- Every later time-scale point lies on the forward orbit from s under a positive lower graininess bound. -/
theorem reaches_from (hs : s ∈ T) (ht : t ∈ T) (hst : s ≤ t)
    (hd : 0 < d) (hl : ∀ u ∈ T, d ≤ T.μ u) : ∃ n : ℕ, T.σ^[n] s = t := by
  have lower (n : ℕ) : s+n*d ≤ T.σ^[n] s ∧ T.σ^[n] s ∈ T := by
    induction n with
    | zero => simpa using hs
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h := hl _ ih.2
      change d ≤ T.σ (T.σ^[n] s) - T.σ^[n] s at h
      exact ⟨by push_cast; linarith [ih.1], T.sigma_mem ih.2⟩
  obtain ⟨N,hN⟩ := exists_nat_gt ((t-s)/d)
  have bound : t ≤ T.σ^[N] s := by linarith [(div_lt_iff₀ hd).mp hN, (lower N).1]
  clear hN
  induction N with
  | zero => exact ⟨0, le_antisymm hst bound⟩
  | succ n ih =>
    by_cases h : t ≤ T.σ^[n] s
    · exact ih h
    · exact ⟨n+1, le_antisymm (by rw [Function.iterate_succ_apply']; exact T.sigma_le_of_lt ht (lt_of_not_ge h)) bound⟩

/-- The forward polynomial on the actual tail agrees with the AFTS exponential at
regressive parameters. Coefficient extraction from the polynomial is defined at every pole. -/
theorem expansion_eval_deltaExp_from (hs : s ∈ T) (a w : ℂ)
    (hr : T.IsRegressive (fun _ => a+w)) (n : ℕ) :
    (expansion (stepFrom T s) a n).eval w = T.deltaExp (fun _ => a+w) (T.σ^[n] s) s := by
  rw [expansion_eval]
  induction n with
  | zero => simp [exponential]
  | succ n ih =>
    rw [exponential, Function.iterate_succ_apply', T.deltaExp_sigma hr (iterate_mem hs n) hs, ih]
    simp only [stepFrom, Complex.real_smul]
    ring

/-- The causal residue sum. At the nth forward jump of s the contribution of
b/(w-a)^(k+1) is b times the kth coefficient of the forward polynomial about a. -/
def delayedPartialFraction (T : TimeScale) (s : ℝ) (S : Finset ι)
    (a b : ι → ℂ) (k : ι → ℕ) : ℝ → ℂ :=
  Function.extend (fun n : ℕ => T.σ^[n] s)
    (fun n => ∑ i ∈ S, b i * residueSignal (stepFrom T s) (a i) (k i) n) (fun _ => 0)

theorem delayedPartialFraction_before (S : Finset ι) (a b : ι → ℂ) (k : ι → ℕ) (ht : t < s) :
    delayedPartialFraction T s S a b k t = 0 := by
  apply Function.extend_apply'
  rintro ⟨n, rfl⟩
  have mono : Monotone (fun n : ℕ => T.σ^[n] s) := monotone_nat_of_le_succ fun j => by
    rw [Function.iterate_succ_apply']; exact T.le_sigma _
  exact ht.not_ge (mono (Nat.zero_le n))

theorem delayedPartialFraction_sample (S : Finset ι) (a b : ι → ℂ) (k : ι → ℕ)
    (hs : s ∈ T) (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t) (n : ℕ) :
    delayedPartialFraction T s S a b k (T.σ^[n] s) =
      ∑ i ∈ S, b i * residueSignal (stepFrom T s) (a i) (k i) n := by
  have mono : StrictMono (fun n : ℕ => T.σ^[n] s) := strictMono_nat_of_lt_succ fun j => by
    rw [Function.iterate_succ_apply']
    exact sub_pos.mp (hd.trans_le (hl _ (iterate_mem hs j)))
  exact mono.injective.extend_apply _ _ n

theorem delayed_samples (S : Finset ι) (a b : ι → ℂ) (k : ι → ℕ)
    (h₀ : (0 : ℝ) ∈ T) (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t) (j : ℕ) :
    delayedPartialFraction T (node T j) S a b k ∘ node T =
      insertDelay j (fun n => ∑ i ∈ S, b i * residueSignal (shiftedGrid (step T) j) (a i) (k i) n) := by
  have grid : stepFrom T (node T j) = shiftedGrid (step T) j :=
    funext fun n => congrArg T.μ (iterate_node T j n)
  funext n
  by_cases hj : j ≤ n
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
    simpa only [Function.comp_apply, ← iterate_node, insertDelay, Nat.le_add_right,
      ite_true, Nat.add_sub_cancel_left, grid] using
      delayedPartialFraction_sample S a b k (node_mem T h₀ j) hd hl r
  · have mono : StrictMono (node T) := strictMono_nat_of_lt_succ fun m =>
      sub_pos.mp (hd.trans_le (hl _ (node_mem T h₀ m)))
    simpa only [Function.comp_apply, insertDelay, ite_eq_right hj] using
      delayedPartialFraction_before S a b k (mono (lt_of_not_ge hj))

private theorem growth_tail_le {μ : ℕ → ℝ} (hm : ∀ n, 0 ≤ μ n) (hc : 0 ≤ c) (j n : ℕ) :
    growth (shiftedGrid μ j) c n ≤ growth μ c (j+n) := by
  have mono : Monotone (growth μ c) := monotone_nat_of_le_succ fun m =>
    le_mul_of_one_le_right (growth_nonneg hm hc m) (by linarith [mul_nonneg (hm m) hc])
  induction n with
  | zero => exact mono (Nat.zero_le j)
  | succ n ih =>
    exact mul_le_mul_of_nonneg_right ih (by change 0 ≤ 1+μ (j+n)*c; linarith [mul_nonneg (hm (j+n)) hc])

/-- Definition 2.1 for all orders and all supplied poles. The common exterior
ensures absolute delta-integrability. Only the transform frequency must be regressive. -/
theorem definition_2_1_partial_fractions (S : Finset ι) (a b : ι → ℂ) (k : ι → ℕ)
    (h₀ : (0 : ℝ) ∈ T) (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t) (hu : ∀ t ∈ T, T.μ t ≤ H)
    (hτ : τ ∈ T) (hτ₀ : 0 ≤ τ) (hc : 0 ≤ c) (ha : ∀ i ∈ S, ‖a i‖+1 ≤ c)
    (hz : 1+d*c < ‖1+(d:ℂ)*z‖) :
    z ∈ convergenceDomain T (delayedPartialFraction T (T.σ τ) S a b k) ∧
      laplaceIntegral T (delayedPartialFraction T (T.σ τ) S a b k) z =
        T.deltaExp (T.circleMinus (fun _ => z)) (T.σ τ) 0 *
          (∑ i ∈ S, b i * (z-a i)⁻¹^(k i+1)) := by
  obtain ⟨j, hj⟩ := exists_node_eq h₀ hd hl (T.sigma_mem hτ) (hτ₀.trans (T.le_sigma _))
  rw [← hj]
  let μ := shiftedGrid (step T) j
  let f := delayedPartialFraction T (node T j) S a b k
  have samples := delayed_samples S a b k h₀ hd hl j
  have hM : 0 ≤ ∑ i ∈ S, ‖b i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have data : TypeIIData T f d H c (∑ i ∈ S, ‖b i‖) := by
    apply data_of_sample_bound h₀ hd hl hu hc hM
    intro n
    change ‖(delayedPartialFraction T (node T j) S a b k ∘ node T) n‖ ≤ _
    rw [samples]
    by_cases hjn : j ≤ n
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hjn
      simp only [insertDelay, Nat.le_add_right, ite_true, Nat.add_sub_cancel_left]
      exact (partialFraction_bound S a b k (μ := μ) (fun _ => T.mu_nonneg _) hc ha r).trans
        (mul_le_mul_of_nonneg_left (growth_tail_le (μ := step T) (fun _ => T.mu_nonneg _) hc j r) hM)
    · simp only [insertDelay, ite_eq_right hjn, norm_zero]
      exact mul_nonneg hM (growth_nonneg (fun _ => T.mu_nonneg _) hc n)
  have reg := regressive_of_domain T hd hl hc hz
  refine ⟨⟨reg, (theorem_1_1 T h₀ f hd hl hu hc hM hz data.growth_bound).1⟩, ?_⟩
  have tail := rational_inversion (μ := μ) S a b k hd (fun n => hl _ (node_mem T h₀ (j+n)))
    (fun n => hu _ (node_mem T h₀ (j+n))) (fun i hi => lt_of_le_of_lt (by gcongr; exact ha i hi) hz)
    (fun i hi => ne_pole_of_exterior hd (ha i hi) hz)
    (fun n => by simpa only [μ, shiftedGrid, step, Complex.real_smul] using
      reg.one_add_mu_smul_ne_zero (node_mem T h₀ (j+n)))
  rw [laplaceIntegral_eq_transform data hz, samples, ← kernel_eq_deltaExp T h₀ reg]
  exact (causal_shift_sum j tail).tsum_eq

/-- Compare the delayed and undelayed AFTS integrals at the same frequency. -/
theorem laplaceIntegral_delay_sigma (S : Finset ι) (a b : ι → ℂ) (k : ι → ℕ)
    (h₀ : (0 : ℝ) ∈ T) (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t) (hu : ∀ t ∈ T, T.μ t ≤ H)
    (hτ : τ ∈ T) (hτ₀ : 0 ≤ τ) (hc : 0 ≤ c) (ha : ∀ i ∈ S, ‖a i‖+1 ≤ c)
    (hz : 1+d*c < ‖1+(d:ℂ)*z‖) :
    laplaceIntegral T (delayedPartialFraction T (T.σ τ) S a b k) z =
      T.deltaExp (T.circleMinus (fun _ => z)) (T.σ τ) 0 *
        laplaceIntegral T (partialFractionInverse T S a b k) z := by
  rw [theorem_1_4_rational T S a b k h₀ hd hl hu hc ha hz]
  exact (definition_2_1_partial_fractions S a b k h₀ hd hl hu hτ hτ₀ hc ha hz).2

/-- The same delayed transform in the native AFTS improper-integral relation. -/
theorem hasLaplace_partialFractions_sigma (S : Finset ι) (a b : ι → ℂ) (k : ι → ℕ)
    (h₀ : (0 : ℝ) ∈ T) (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t) (hu : ∀ t ∈ T, T.μ t ≤ H)
    (hτ : τ ∈ T) (hτ₀ : 0 ≤ τ) (hc : 0 ≤ c) (ha : ∀ i ∈ S, ‖a i‖+1 ≤ c)
    (hz : 1+d*c < ‖1+(d:ℂ)*z‖) :
    TimeScale.Laplace.HasLaplace T (delayedPartialFraction T (T.σ τ) S a b k) z
      (T.deltaExp (T.circleMinus (fun _ => z)) (T.σ τ) 0 * (∑ i ∈ S, b i * (z-a i)⁻¹^(k i+1))) := by
  obtain ⟨dom, value⟩ := definition_2_1_partial_fractions S a b k h₀ hd hl hu hτ hτ₀ hc ha hz
  rw [← value]
  exact hasLaplace_of_mem_convergenceDomain dom

/-- The pole at -1/μ(s) gives a one-sample signal. Omitting this nonregressive
pole would lose its entire contribution, even on a variable-graininess scale. -/
theorem nonregressive_simple_pole_delay (hs : s ∈ T) (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t) :
    let a : ℂ := -(T.μ s : ℂ)⁻¹
    let f := delayedPartialFraction T s {()} (fun _ => a) (fun _ => 1) (fun _ => 0)
    ¬ T.IsRegressive (fun _ => a) ∧ f s = 1 ∧ ∀ n : ℕ, f (T.σ^[n+1] s) = 0 := by
  dsimp only
  let a : ℂ := -(T.μ s : ℂ)⁻¹
  have hm : (T.μ s : ℂ) ≠ 0 := by exact_mod_cast (hd.trans_le (hl _ hs)).ne'
  have kill : 1 + (T.μ s : ℂ)*a = 0 := by simp [a, hm]
  have sample (n : ℕ) := delayedPartialFraction_sample {()} (fun _ => a) (fun _ => 1)
    (fun _ => 0) hs hd hl n
  simp only [Finset.sum_singleton, one_mul, residue_zero_order] at sample
  refine ⟨fun hr => (hr.one_add_mu_smul_ne_zero hs) (by simpa only [Complex.real_smul] using kill),
    sample 0, fun n => (sample (n+1)).trans ?_⟩
  induction n with
  | zero => simpa [exponential, stepFrom] using kill
  | succ n ih => rw [exponential, ih, zero_mul]

end
end LaplaceRevisited.AFTS

