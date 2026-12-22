import LaplaceAFTS.ExponentialDelay
import TimeScales.Laplace.Convolution

/-! Example 2.1 for the trigonometric and hyperbolic delays. -/
namespace LaplaceRevisited.AFTS
noncomputable section

/-- Two simple-pole summands, indexed separately even when the poles coincide. -/
def twoPoleDelay (T : TimeScale) (s : ℝ) (p q bPos bNeg : ℂ) :=
  delayedPartialFraction T s Finset.univ
    (fun i : Bool => if i then p else q)
    (fun i : Bool => if i then bPos else bNeg) (fun _ => 0)

/-- The trigonometric poles for a real frequency. -/
abbrev trigPoleDelay (T : TimeScale) (s : ℝ) (a : ℝ) (bPos bNeg : ℂ) :=
  twoPoleDelay T s (Complex.I * a) (-Complex.I * a) bPos bNeg

variable {T : TimeScale} {τ t d : ℝ}

private theorem twoPoleDelay_eq {p q : ℂ} (bPos bNeg : ℂ) (hτ : τ ∈ T) (ht : t ∈ T)
    (hd : 0 < d) (hl : ∀ u ∈ T, d ≤ T.μ u)
    (hp : T.IsRegressive (fun _ => p)) (hm : T.IsRegressive (fun _ => q)) :
    twoPoleDelay T (T.σ τ) p q bPos bNeg t =
      if T.σ τ ≤ t then
        bPos * T.deltaExp (fun _ => p) t (T.σ τ) +
        bNeg * T.deltaExp (fun _ => q) t (T.σ τ)
      else 0 := by
  split_ifs with h
  · obtain ⟨n,rfl⟩ := reaches_from (T.sigma_mem hτ) ht h hd hl
    unfold twoPoleDelay
    rw [delayedPartialFraction_sample _ _ _ _ (T.sigma_mem hτ) hd hl]
    rw [Fintype.sum_bool]
    change bPos * residueSignal _ p 0 n +
      bNeg * residueSignal _ q 0 n = _
    rw [residueSignal_deltaExp (T.sigma_mem hτ) hp, residueSignal_deltaExp (T.sigma_mem hτ) hm]
  · exact delayedPartialFraction_before _ _ _ _ (lt_of_not_ge h)

/-- The causal sine delay uses opposite weights at the two poles. -/
theorem example_2_1_sine (a : ℝ) (hτ : τ ∈ T) (ht : t ∈ T)
    (hd : 0 < d) (hl : ∀ u ∈ T, d ≤ T.μ u) :
    trigPoleDelay T (T.σ τ) a (1/(2*Complex.I)) (-(1/(2*Complex.I))) t =
      if T.σ τ ≤ t then TimeScale.SecondOrder.sinΔ T (fun _ => (a:ℂ)) t (T.σ τ) else 0 := by
  obtain ⟨hp, hm⟩ := TimeScale.Laplace.isRegressive_I_mul_real (T := T) a
  rw [trigPoleDelay, twoPoleDelay_eq _ _ hτ ht hd hl hp hm]
  split_ifs <;> simp only [TimeScale.SecondOrder.sinΔ, div_eq_mul_inv] <;> ring

/-- The causal cosine delay uses equal weights at the two poles. -/
theorem example_2_1_cosine (a : ℝ) (hτ : τ ∈ T) (ht : t ∈ T)
    (hd : 0 < d) (hl : ∀ u ∈ T, d ≤ T.μ u) :
    trigPoleDelay T (T.σ τ) a (1/2) (1/2) t =
      if T.σ τ ≤ t then TimeScale.SecondOrder.cosΔ T (fun _ => (a:ℂ)) t (T.σ τ) else 0 := by
  obtain ⟨hp, hm⟩ := TimeScale.Laplace.isRegressive_I_mul_real (T := T) a
  rw [trigPoleDelay, twoPoleDelay_eq _ _ hτ ht hd hl hp hm]
  split_ifs <;> simp only [TimeScale.SecondOrder.cosΔ, div_eq_mul_inv] <;> ring

/-- The causal hyperbolic sine is the half-difference of the two exponential delays. -/
theorem example_2_1_sinh (a : ℂ) (hτ : τ ∈ T) (ht : t ∈ T)
    (hd : 0 < d) (hl : ∀ u ∈ T, d ≤ T.μ u)
    (hp : T.IsRegressive (fun _ => a)) (hm : T.IsRegressive (fun _ => -a)) :
    twoPoleDelay T (T.σ τ) a (-a) (1/2) (-(1/2)) t =
      if T.σ τ ≤ t then TimeScale.SecondOrder.sinhΔ T (fun _ => a) t (T.σ τ) else 0 := by
  rw [twoPoleDelay_eq _ _ hτ ht hd hl hp hm]
  split_ifs <;> simp only [TimeScale.SecondOrder.sinhΔ, Pi.neg_def, div_eq_mul_inv]; ring

/-- The causal hyperbolic cosine is the half-sum of the two exponential delays. -/
theorem example_2_1_cosh (a : ℂ) (hτ : τ ∈ T) (ht : t ∈ T)
    (hd : 0 < d) (hl : ∀ u ∈ T, d ≤ T.μ u)
    (hp : T.IsRegressive (fun _ => a)) (hm : T.IsRegressive (fun _ => -a)) :
    twoPoleDelay T (T.σ τ) a (-a) (1/2) (1/2) t =
      if T.σ τ ≤ t then TimeScale.SecondOrder.coshΔ T (fun _ => a) t (T.σ τ) else 0 := by
  rw [twoPoleDelay_eq _ _ hτ ht hd hl hp hm]
  split_ifs <;> simp only [TimeScale.SecondOrder.coshΔ, Pi.neg_def, div_eq_mul_inv]; ring

end
end LaplaceRevisited.AFTS

