import LaplaceAFTS.Values
import TimeScales.Laplace.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Definition 2.1 of Davis et al., p. 1301, for the delayed unit step. -/

namespace LaplaceRevisited.AFTS
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

variable {T : TimeScale} {s τ d H : ℝ} {z X : ℂ}

/-- The step includes its activation point. -/
def unitStepFrom (s t : ℝ) : ℂ := if s ≤ t then 1 else 0

/-- At a genuinely integrable regressive frequency, the delta-measure integral
also gives the AFTS improper Laplace transform along all time-scale endpoints. -/
theorem hasLaplace_of_mem_convergenceDomain {f : ℝ → ℂ} (hz : z ∈ convergenceDomain T f) :
    TimeScale.Laplace.HasLaplace T f z (laplaceIntegral T f z) := by
  have hb : Tendsto id (TimeScale.Laplace.atTopT T) atTop := tendsto_id.mono_left inf_le_left
  have hlim := tendsto_integral_Ico_integral_Ici 0 hz.2 (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
  refine ⟨hz.1, (hlim.mono_left (show TimeScale.Laplace.atTopT T ≤ atTop from inf_le_left)).congr' ?_⟩
  filter_upwards [hb.eventually_ge_atTop 0] with b hnonneg
  exact (T.deltaIntegral_of_le (integrand T z f) (show 0 ≤ b from hnonneg)).symm

/-- The finite-endpoint identity retains both boundary terms. It requires no
graininess bounds, decay hypothesis, or division by the spectral parameter. -/
theorem unitStep_finite (h₀ : (0 : ℝ) ∈ T) (hs : s ∈ T) (hs₀ : 0 ≤ s)
    {b : ℝ} (hb : b ∈ T) (hsb : s ≤ b) (hr : T.IsRegressive (fun _ => z)) :
    z * T.deltaIntegral (integrand T z (unitStepFrom s)) 0 b =
      T.deltaExp (T.circleMinus (fun _ => z)) s 0 -
      T.deltaExp (T.circleMinus (fun _ => z)) b 0 := by
  let K := TimeScale.Laplace.laplaceKernel T z
  have cut : integrand T z (unitStepFrom s) = (Ici s).indicator K := by
    funext t
    by_cases h : s ≤ t <;> simp [integrand, unitStepFrom, K, TimeScale.Laplace.laplaceKernel, h]
  have interval : Ico 0 b ∩ Ici s = Ico s b := by
    ext t
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hs₀.trans h.1, h.2⟩, h.1⟩⟩
  have hderiv (t : ℝ) (ht : t ∈ T.kappa) :
      T.HasDeltaDerivAt (fun u => -T.deltaExp (T.circleMinus (fun _ => z)) u 0) (z * K t) t := by
    convert (T.hasDeltaDerivAt_deltaExp hr.circleMinus h₀ ht.1).neg using 1
    rw [show K t = _ from (TimeScale.Laplace.deltaExp_circleMinus_sigma hr h₀ ht.1).1]
    simp only [TimeScale.circleMinus, Complex.real_smul]
    ring
  rw [T.deltaIntegral_of_le _ (hs₀.trans hsb), cut, setIntegral_indicator measurableSet_Ici,
    interval, ← T.deltaIntegral_of_le K hsb, ← T.deltaIntegral_const_mul,
    T.deltaIntegral_eq_sub_of_hasDeltaDerivAt
      ((T.isRdContinuous_const z).mul (TimeScale.Laplace.isRdContinuous_laplaceKernel h₀ hr)) hderiv hs hb]
  ring

/-- On any scale with a positive lower graininess bound, every existing
regressive improper transform of the step has the asserted value. -/
theorem unitStep_value_of_hasLaplace (h₀ : (0 : ℝ) ∈ T) (hd : 0 < d)
    (hl : ∀ t ∈ T, d ≤ T.μ t) (hs : s ∈ T) (hs₀ : 0 ≤ s)
    (h : TimeScale.Laplace.HasLaplace T (unitStepFrom s) z X) :
    X = T.deltaExp (T.circleMinus (fun _ => z)) s 0 / z := by
  let I (n : ℕ) := T.deltaIntegral (integrand T z (unitStepFrom s)) 0 (node T n)
  let E (n : ℕ) := T.deltaExp (T.circleMinus (fun _ => z)) (node T (n+1)) 0
  have hI : Tendsto I atTop (𝓝 X) := samples_tendsto h₀ hd hl h.2
  have hnext : Tendsto (fun n => I (n+1)) atTop (𝓝 X) := hI.comp (tendsto_add_atTop_nat 1)
  have hdiff : Tendsto (fun n => I (n+1) - I n) atTop (𝓝 0) := by simpa using hnext.sub hI
  have mono : Monotone (node T) := monotone_nat_of_le_succ fun n => T.le_sigma _
  obtain ⟨j, hj⟩ := exists_node_eq h₀ hd hl hs hs₀
  have activated : ∀ᶠ n in atTop, s ≤ node T n :=
    (eventually_ge_atTop j).mono fun n hn => hj ▸ mono hn
  have increment : ∀ᶠ n in atTop, I (n+1) - I n = (step T n : ℂ) * E n := by
    filter_upwards [activated] with n hn
    simp only [I, ← partialSum_eq_deltaIntegral T h₀ h.1, Finset.sum_range_succ,
      add_sub_cancel_left, term, Function.comp_apply, unitStepFrom, hn, ↓reduceIte, mul_one,
      kernel_eq_deltaExp T h₀ h.1, E]
  have hE : Tendsto E atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n => ‖I (n+1) - I n‖ / d) ?_ ?_
    · filter_upwards [increment] with n hn
      rw [hn, norm_mul, Complex.norm_real, Real.norm_of_nonneg (T.mu_nonneg _), le_div_iff₀ hd]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right (hl _ (node_mem T h₀ n)) (norm_nonneg (E n))
    · simpa using hdiff.norm.div_const d
  let A := T.deltaExp (T.circleMinus (fun _ => z)) s 0
  have hboundary : (fun n => z * I (n+1)) =ᶠ[atTop] (fun n => A - E n) := by
    filter_upwards [activated] with n hn
    exact unitStep_finite h₀ hs hs₀ (node_mem T h₀ _) (hn.trans (mono (Nat.le_succ n))) h.1
  have hval : z * X = A := tendsto_nhds_unique_of_eventuallyEq (hnext.const_mul z)
    (by simpa using hE.const_sub A) hboundary
  have hz : z ≠ 0 := by
    rintro rfl
    exact T.deltaExp_ne_zero _ _ _ (by simpa only [zero_mul] using hval.symm)
  exact (eq_div_iff hz).2 ((mul_comm X z).trans hval)

/-- Every delayed unit step has a type II bound of one at growth rate zero. -/
theorem unitStep_typeII (h₀ : (0 : ℝ) ∈ T) (hd : 0 < d)
    (hl : ∀ t ∈ T, d ≤ T.μ t) (hu : ∀ t ∈ T, T.μ t ≤ H) (s : ℝ) :
    TypeIIData T (unitStepFrom s) d H 0 1 := by
  have hg (n : ℕ) : growth (step T) 0 n = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [growth, ih]
  apply data_of_sample_bound h₀ hd hl hu le_rfl zero_le_one
  intro n
  rw [hg, one_mul]
  unfold unitStepFrom
  split <;> simp

/-- Definition 2.1 for the step at the forward jump of τ. The strict Hilger
exterior for growth constant zero guarantees absolute convergence. -/
theorem definition_2_1_unit_step (h₀ : (0 : ℝ) ∈ T) (hd : 0 < d)
    (hl : ∀ t ∈ T, d ≤ T.μ t) (hu : ∀ t ∈ T, T.μ t ≤ H)
    (hτ : τ ∈ T) (hτ₀ : 0 ≤ τ) (hz : 1 < ‖1 + (d : ℂ)*z‖) :
    z ∈ convergenceDomain T (unitStepFrom (T.σ τ)) ∧
      laplaceIntegral T (unitStepFrom (T.σ τ)) z =
        T.deltaExp (T.circleMinus (fun _ => z)) (T.σ τ) 0 / z := by
  have data := unitStep_typeII h₀ hd hl hu (T.σ τ)
  have hext : 1+d*0 < ‖1 + (d : ℂ)*z‖ := by simpa using hz
  have dom : z ∈ convergenceDomain T (unitStepFrom (T.σ τ)) :=
    ⟨regressive_of_domain T hd hl le_rfl hext,
     (theorem_1_1 T h₀ _ hd hl hu le_rfl zero_le_one hext data.growth_bound).1⟩
  exact ⟨dom, unitStep_value_of_hasLaplace h₀ hd hl (T.sigma_mem hτ) (hτ₀.trans (T.le_sigma _))
    (hasLaplace_of_mem_convergenceDomain dom)⟩

/-- The same identity in AFTS's native improper-transform relation. -/
theorem hasLaplace_unitStep_sigma (h₀ : (0 : ℝ) ∈ T) (hd : 0 < d)
    (hl : ∀ t ∈ T, d ≤ T.μ t) (hu : ∀ t ∈ T, T.μ t ≤ H)
    (hτ : τ ∈ T) (hτ₀ : 0 ≤ τ) (hz : 1 < ‖1 + (d : ℂ)*z‖) :
    TimeScale.Laplace.HasLaplace T (unitStepFrom (T.σ τ)) z
      (T.deltaExp (T.circleMinus (fun _ => z)) (T.σ τ) 0 / z) := by
  obtain ⟨dom, value⟩ := definition_2_1_unit_step h₀ hd hl hu hτ hτ₀ hz
  rw [← value]
  exact hasLaplace_of_mem_convergenceDomain dom

end
end LaplaceRevisited.AFTS
