import LaplaceAFTS.OriginFunctional

/-! Section 3, p. 1306. Unilateral weak derivatives act on original tests.
The causal step includes the endpoint jump from its zero left trace. -/
namespace LaplaceRevisited.AFTS
open Filter Topology
noncomputable section

variable {T : TimeScale}

/-- The truncated weak pairing of the causal unit step with a test derivative:
the step has value one throughout the unilateral integral. -/
def weakStepPair (T : TimeScale) (g' : ℝ → ℂ) (b : ℝ) : ℂ :=
  -T.deltaIntegral g' 0 b

theorem weakStep_boundary {g g' : ℝ → ℂ} (h₀ : (0 : ℝ) ∈ T) {b : ℝ} (hb : b ∈ T)
    (hr : T.IsRdContinuous g') (hg : ∀ t ∈ T.kappa, T.HasDeltaDerivAt g (g' t) t) :
    weakStepPair T g' b = originDelta g - g b := by
  rw [weakStepPair, T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hr hg h₀ hb]
  change -(g b - g 0) = g 0 - g b
  abel

/-- A cutoff at which the test vanishes leaves exactly the origin evaluation. -/
theorem weakStep_compact {g g' : ℝ → ℂ} (h₀ : (0 : ℝ) ∈ T) {b : ℝ} (hb : b ∈ T)
    (hr : T.IsRdContinuous g') (hg : ∀ t ∈ T.kappa, T.HasDeltaDerivAt g (g' t) t)
    (hend : g b = 0) : weakStepPair T g' b = originDelta g := by
  rw [weakStep_boundary h₀ hb hr hg, hend, sub_zero]

/-- On tests decaying at infinity, the improper weak pairing is δ₀(g). -/
theorem weakStep_tendsto {g g' : ℝ → ℂ} (h₀ : (0 : ℝ) ∈ T)
    (hr : T.IsRdContinuous g') (hg : ∀ t ∈ T.kappa, T.HasDeltaDerivAt g (g' t) t)
    (hend : Tendsto g (TimeScale.Laplace.atTopT T) (𝓝 0)) :
    Tendsto (weakStepPair T g') (TimeScale.Laplace.atTopT T) (𝓝 (originDelta g)) := by
  have h := (tendsto_const_nhds (x := originDelta g) (f := TimeScale.Laplace.atTopT T)).sub hend
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [TimeScale.Laplace.eventually_mem_atTopT (T := T)] with b hb
  exact (weakStep_boundary h₀ hb hr hg).symm

/-- A test contributes its value and its forward delta derivative at the origin.
The weak derivative acts linearly on these data by minus the second projection. -/
def weakOriginDerivative : (ℂ × ℂ) →ₗ[ℂ] ℂ := -LinearMap.snd ℂ ℂ ℂ

def originJet (T : TimeScale) (g : ℝ → ℂ) : ℂ × ℂ := (g 0, T.deltaDeriv g 0)

theorem weakOriginDerivative_apply {g : ℝ → ℂ} {v : ℂ} (h₀ : (0 : ℝ) ∈ T.kappa)
    (hg : T.HasDeltaDerivAt g v 0) : weakOriginDerivative (originJet T g) = -v :=
  congrArg Neg.neg (hg.deltaDeriv_eq h₀)

/-- Test the first derivative on the same unshifted exponential as in Definition 3.1. -/
def weakOriginDerivativeTransform (T : TimeScale) (z : ℂ) : ℂ :=
  weakOriginDerivative (originJet T (fun t => T.deltaExp (T.circleMinus (fun _ => z)) t 0))

theorem weakOriginDerivative_transform {z : ℂ} (h₀ : (0 : ℝ) ∈ T.kappa)
    (hz : T.IsRegressive (fun _ => z)) :
    weakOriginDerivativeTransform T z = z / (1 + (T.μ 0 : ℂ) * z) := by
  unfold weakOriginDerivativeTransform
  rw [weakOriginDerivative_apply h₀ (T.hasDeltaDerivAt_deltaExp hz.circleMinus h₀.1 h₀.1)]
  simp [TimeScale.circleMinus, Complex.real_smul, neg_div]

theorem weakOriginDerivative_transform_eq_iff {z : ℂ} (h₀ : (0 : ℝ) ∈ T.kappa)
    (hz : T.IsRegressive (fun _ => z)) :
    weakOriginDerivativeTransform T z = z ↔ z = 0 ∨ T.μ 0 = 0 := by
  rw [weakOriginDerivative_transform h₀ hz]
  constructor
  · intro e
    by_cases h : z = 0
    · exact Or.inl h
    right
    have he := (div_eq_iff (TimeScale.Laplace.one_add_mu_mul_ne_zero_of_isRegressive hz h₀.1)).mp e
    have hp : (T.μ 0 : ℂ) * z * z = 0 := by linear_combination -he
    exact_mod_cast (mul_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right h)).resolve_right h
  · rintro (rfl | hm) <;> simp [*]

/-- Frequency one witnesses the failure at every right-scattered origin. -/
theorem weakOriginDerivative_one_ne (hs : T.IsRightScattered 0) :
    weakOriginDerivativeTransform T 1 ≠ 1 := by
  have hr : T.IsRegressive (fun _ => (1 : ℂ)) := by
    refine ⟨TimeScale.isRdContinuous_const T _, fun t _ => ?_⟩
    rw [Complex.real_smul, mul_one]
    exact_mod_cast (show 1 + T.μ t ≠ 0 by linarith [T.mu_nonneg t])
  rw [ne_eq, weakOriginDerivative_transform_eq_iff (T.mem_kappa_of_isRightScattered hs) hr]
  simp [hs.mu_pos.ne']

end
end LaplaceRevisited.AFTS
