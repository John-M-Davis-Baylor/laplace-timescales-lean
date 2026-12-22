import LaplaceAFTS.Uniqueness
import TimeScales.Laplace.Basic

/-! The Hilger pulse and Dirac functional in Example 1.4 and Definition 3.1, p. 1304. The unilateral test data and the choice of
kernel in the transform of a functional are made explicit. -/
namespace LaplaceRevisited.AFTS
open Set MeasureTheory Filter
noncomputable section

/-- The data supplied by the shifted test on the unilateral time scale. -/
def shiftedTest (T : TimeScale) (f : ℝ → ℂ) (t : ↥((T : Set ℝ) ∩ Ici (0 : ℝ))) : ℂ := f (T.σ t)

/-- Even the identically zero shifted test has two preimages with different
origin values when zero is right-scattered. -/
theorem shiftedTest_loses_origin {T : TimeScale} (hs : T.IsRightScattered 0) :
    ∃ f : ℝ → ℂ, shiftedTest T f = shiftedTest T (fun _ => 0) ∧ f 0 = 1 := by
  refine ⟨fun u => if u = 0 then 1 else 0, ?_, by simp⟩
  funext t
  have pos : 0 < T.σ t := hs.2.trans_le (T.sigma_mono t.property.1 t.property.2)
  simp [shiftedTest,pos.ne']

/-- Origin evaluation factors through the unilateral shift exactly when the
forward jump fixes zero. The proposed recovery map need not be linear. -/
theorem shiftedTest_recovers_origin_iff {T : TimeScale} (h₀ : (0:ℝ) ∈ T) :
    (∃ L : (↥((T : Set ℝ) ∩ Ici (0 : ℝ)) → ℂ) → ℂ, ∀ f : ℝ → ℂ, L (shiftedTest T f) = f 0) ↔
      T.σ 0 = 0 := by
  constructor
  · rintro ⟨L,hL⟩
    by_contra h
    obtain ⟨f,hf,h1⟩ := shiftedTest_loses_origin (T := T)
      ⟨h₀,lt_of_le_of_ne (T.le_sigma 0) (Ne.symm h)⟩
    have he := hL f
    rw [hf,hL,h1] at he
    exact zero_ne_one he
  · intro h
    exact ⟨fun test => test ⟨0,h₀,show (0:ℝ) ≤ 0 from le_rfl⟩, fun f => congrArg f h⟩

/-- The Dirac functional at a evaluates the original complex test there. -/
def diracAt (a : ℝ) : (ℝ → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj a

/-- The Dirac functional acts linearly on the original test. -/
def originDelta : (ℝ → ℂ) →ₗ[ℂ] ℂ := diracAt 0

/-- Extend the transform to functionals by testing on the unshifted
exponential. The kernel in the ordinary AFTS integral is its forward shift. -/
def functionalTransform (T : TimeScale) (L : (ℝ → ℂ) →ₗ[ℂ] ℂ) (z : ℂ) :=
  L (fun t => T.deltaExp (T.circleMinus (fun _ => z)) t 0)

/-- Evaluation on the functional-transform kernel at its base test point. -/
theorem diracAt_transform (T : TimeScale) (a : ℝ) (z : ℂ) :
    functionalTransform T (diracAt a) z = T.deltaExp (T.circleMinus (fun _ => z)) a 0 := rfl

/-- Example 1.4, right-dense case: the forward shift fixes the point of
evaluation, so the paper's shifted kernel gives the same Dirac transform. -/
theorem diracAt_shiftedKernel_of_rightDense {T : TimeScale} {a : ℝ}
    (ha : T.IsRightDense a) (z : ℂ) :
    diracAt a (TimeScale.Laplace.laplaceKernel T z) = functionalTransform T (diracAt a) z := by
  change T.deltaExp (T.circleMinus (fun _ => z)) (T.σ a) 0 = _
  rw [ha.sigma_eq, diracAt_transform]

theorem originDelta_transform (T : TimeScale) (z : ℂ) :
    functionalTransform T originDelta z = 1 := T.deltaExp_self _ _

/-- Evaluation of the shifted AFTS kernel records the first graininess. -/
theorem originDelta_shiftedKernel {T : TimeScale} (h₀ : (0:ℝ) ∈ T) {z : ℂ}
    (hz : T.IsRegressive (fun _ => z)) :
    originDelta (TimeScale.Laplace.laplaceKernel T z) = 1/(1+(T.μ 0:ℂ)*z) := by
  simpa only [originDelta, diracAt, LinearMap.proj_apply,T.deltaExp_self] using
    (TimeScale.Laplace.deltaExp_circleMinus_sigma hz h₀ h₀).1

/-- At a right-dense point the half-open delta averages used in Section 3
converge along time-scale endpoints from the right. -/
theorem rightDense_deltaAverage {T : TimeScale} {a : ℝ} (ha : T.IsRightDense a)
    {g : ℝ → ℂ} (hg : T.IsRdContinuous g) :
    Tendsto (fun b => ((b-a)⁻¹ : ℝ) • T.deltaIntegral g a b)
      (nhdsWithin a ((T : Set ℝ) ∩ Ioi a)) (nhds (g a)) := by
  have h := (T.hasDeltaDerivAt_iff_hasDerivWithinAt ha.sigma_eq).mp
    (T.hasDeltaDerivAt_deltaIntegral hg ha.mem ha.mem)
  have hlim := (hasDerivWithinAt_iff_tendsto_slope.mp h).mono_left
    (nhdsWithin_mono _ (show (T : Set ℝ) ∩ Ioi a ⊆ (T : Set ℝ) \ {a} from
      fun _ hx => ⟨hx.1, ne_of_gt hx.2⟩))
  apply hlim.congr
  intro b
  rw [slope_def_module, T.deltaIntegral_self, sub_zero]

/-- The paper's closed upper endpoint includes its atom whenever b is
right-scattered. The half-open integral in the following line omits this mass. -/
theorem closedPulse_mass {T : TimeScale} {a b : ℝ} (ha : a ∈ T)
    (hb : T.IsRightScattered b) (hab : a ≤ b) :
    T.deltaMeasure (Icc a b) = ENNReal.ofReal (b-a) + ENNReal.ofReal (T.μ b) := by
  rw [← Ico_union_right hab, measure_union (by simp [Set.disjoint_singleton_right])
    (measurableSet_singleton b), T.deltaMeasure_Ico ha hb.mem, deltaMeasure_singleton_of_scattered hb]

/-- Already on the real line the Laplace kernel is outside the compactly
supported test space in Figure 4. -/
theorem laplaceKernel_not_compactlySupported (z : ℂ) :
    ¬ HasCompactSupport (TimeScale.Laplace.laplaceKernel TimeScale.reals z) := by
  have hs : Function.support (TimeScale.Laplace.laplaceKernel TimeScale.reals z) = univ :=
    Set.eq_univ_of_forall fun t => TimeScale.reals.deltaExp_ne_zero _ _ _
  intro hc
  have compact : IsCompact (univ : Set ℝ) := by simpa [HasCompactSupport, tsupport, hs] using hc
  exact not_bddAbove_univ compact.bddAbove

/-- The normalized Hilger pulse from Example 1.4, supported at a single point. -/
def hilgerPulse (T : TimeScale) (a t : ℝ) : ℂ := if t = a then (T.μ a : ℂ)⁻¹ else 0

/-- Integrating the pulse over any set containing its atom evaluates the test there. -/
theorem hilgerPulse_pair {T : TimeScale} {a : ℝ} (hs : T.IsRightScattered a)
    {s : Set ℝ} (ha : a ∈ s) (g : ℝ → ℂ) :
    (∫ t in s, hilgerPulse T a t * g t ∂T.deltaMeasure) = g a := by
  have eq : (fun t => hilgerPulse T a t * g t) =
      ({a} : Set ℝ).indicator (fun t => (T.μ a : ℂ)⁻¹ * g t) := by
    funext t
    by_cases h : t = a <;> simp [hilgerPulse, Set.indicator, h]
  have hm : (T.μ a : ℂ) ≠ 0 := by exact_mod_cast hs.mu_pos.ne'
  rw [eq, setIntegral_indicator (measurableSet_singleton _),
    inter_eq_right.mpr (singleton_subset_iff.mpr ha), integral_singleton,
    measureReal_def, deltaMeasure_singleton_of_scattered hs, ENNReal.toReal_ofReal hs.mu_pos.le,
    Complex.real_smul, ← mul_assoc, mul_inv_cancel₀ hm, one_mul]

/-- The half-line integral evaluates the shifted AFTS kernel at the pulse. -/
theorem hilgerPulse_laplaceIntegral {T : TimeScale} {a : ℝ} (ha : 0 ≤ a)
    (hs : T.IsRightScattered a) (z : ℂ) :
    laplaceIntegral T (hilgerPulse T a) z = T.deltaExp (T.circleMinus (fun _ => z)) (T.σ a) 0 :=
  hilgerPulse_pair hs (s := Ici 0) ha (TimeScale.Laplace.laplaceKernel T z)

/-- Example 1.4 in the AFTS improper-transform convention. Every cutoff past
the pulse gives exactly the stated transform. -/
theorem hilgerPulse_hasLaplace {T : TimeScale} {a : ℝ} (ha : 0 ≤ a)
    (hs : T.IsRightScattered a) {z : ℂ} (hz : T.IsRegressive (fun _ => z)) :
    TimeScale.Laplace.HasLaplace T (hilgerPulse T a) z (T.deltaExp (T.circleMinus (fun _ => z)) (T.σ a) 0) := by
  refine ⟨hz, tendsto_const_nhds.congr' ?_⟩
  have past : ∀ᶠ b in TimeScale.Laplace.atTopT T, a < b :=
    Filter.mem_inf_of_left (Filter.eventually_gt_atTop a)
  filter_upwards [past] with b hb
  symm
  rw [T.deltaIntegral_of_le _ (ha.trans hb.le)]
  exact hilgerPulse_pair hs (s := Ico 0 b) ⟨ha, hb⟩ (TimeScale.Laplace.laplaceKernel T z)

/-- Ordinary Hilger impulse of unit delta area at a right-scattered origin. -/
def hilgerOrigin (T : TimeScale) := hilgerPulse T 0

theorem hilgerOrigin_pair {T : TimeScale} (hs : T.IsRightScattered 0) (g : ℝ → ℂ) :
    (∫ t in Ici 0, hilgerOrigin T t * g t ∂T.deltaMeasure) = g 0 :=
  hilgerPulse_pair hs (s := Ici 0) (show (0 : ℝ) ≤ 0 from le_rfl) g

/-- The printed scattered-case integrand evaluates the original f because
ρ(σ(0)) = 0. It uses data from f that the shifted test can lose. -/
theorem definition_3_1_scattered_pair {T : TimeScale} (hs : T.IsRightScattered 0) (f : ℝ → ℂ) :
    (∫ t in Ici 0, hilgerOrigin T t * f (T.ρ (T.σ t)) ∂T.deltaMeasure) = f 0 := by
  rw [hilgerOrigin_pair hs (fun t => f (T.ρ (T.σ t))), T.rho_sigma_of_isRightScattered hs]

theorem hilgerOrigin_laplaceIntegral {T : TimeScale} (hs : T.IsRightScattered 0) {z : ℂ}
    (hz : T.IsRegressive (fun _ => z)) :
    laplaceIntegral T (hilgerOrigin T) z = 1/(1+(T.μ 0:ℂ)*z) := by
  change (∫ t in Ici 0, hilgerOrigin T t * TimeScale.Laplace.laplaceKernel T z t ∂T.deltaMeasure) = _
  rw [hilgerOrigin_pair hs]
  exact originDelta_shiftedKernel hs.1 hz

end
end LaplaceRevisited.AFTS

