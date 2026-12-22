import LaplaceAFTS.Values
import LaplaceRevisited.InversionWitness
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Theorem 1.4 of Davis et al. The rational transform with zero delay has
the same continuous shadow. Its two simple poles contribute different samples
on the AFTS integer time scale. -/

namespace LaplaceRevisited.AFTS
open Set MeasureTheory Filter
open scoped Topology
noncomputable section

private theorem witness_analyticAt {p : ℂ} (h₀ : p ≠ 0) (h₁ : p + 1 ≠ 0) :
    AnalyticAt ℂ witness p := by
  unfold witness
  fun_prop (disch := exact mul_ne_zero h₀ h₁)

/-- The analytic exterior, uniform decay, and absolute Bromwich-line condition at c = 1. -/
theorem witness_exterior_and_line :
    (∀ z : ℂ, 2 < ‖1 + z‖ → AnalyticAt ℂ witness z) ∧
    Tendsto witness (Bornology.cobounded ℂ) (𝓝 0) ∧
    Integrable (fun y : ℝ => witness (1 + (y : ℂ) * Complex.I)) := by
  refine ⟨fun z hz => witness_analyticAt ?_ ?_, ?_, witness_line_integrable⟩
  · rintro rfl
    norm_num at hz
  · intro h
    rw [add_comm, h] at hz
    norm_num at hz
  · simpa only [Function.comp_def, inv_inv] using
      witness_decay.comp (tendsto_inv₀_cobounded' (α := ℂ))

/-- Exactly two poles, both of order one, in mathlib's meromorphic order convention. -/
theorem witness_order (p : ℂ) :
    meromorphicOrderAt witness p = if p = 0 ∨ p = -1 then (-1 : WithTop ℤ) else 0 := by
  have hm : MeromorphicAt witness p := by unfold witness; fun_prop
  by_cases h₀ : p = 0
  · subst p
    simp only [true_or, ite_true]
    apply (meromorphicOrderAt_eq_int_iff (n := -1) hm).2
    refine ⟨fun z => 1 / (z + 1), by fun_prop (disch := norm_num), by norm_num, ?_⟩
    exact .of_forall fun z => by simp [witness, mul_inv_rev, mul_comm]
  by_cases h₁ : p = -1
  · subst p
    simp only [or_true, ite_true]
    apply (meromorphicOrderAt_eq_int_iff (n := -1) hm).2
    refine ⟨fun z => 1 / z, by fun_prop (disch := norm_num), by norm_num, ?_⟩
    exact .of_forall fun z => by simp [witness, mul_inv_rev]
  · simp only [h₀, h₁, or_self, ite_false]
    have hn : p + 1 ≠ 0 := fun h => h₁ (eq_neg_of_add_eq_zero_left h)
    apply (meromorphicOrderAt_eq_int_iff (n := 0) hm).2
    exact ⟨witness, witness_analyticAt h₀ hn, by simp [witness, h₀, hn], by simp⟩

/-- The rational shadow really is the AFTS transform on the real scale. -/
theorem witness_continuous_shadow {z : ℂ} (hz : 0 < z.re) :
    laplaceIntegral TimeScale.reals (fun t => 1 - Complex.exp (-(t : ℂ))) z = witness z := by
  have h₀ : (-z).re < 0 := by simpa using hz
  have h₁ : (-(z+1)).re < 0 := by simp; linarith
  have hn₀ : z ≠ 0 := by rintro rfl; simp at hz
  have hn₁ : z+1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have he : TimeScale.reals.circleMinus (fun _ => z) = fun _ => -z := by
    funext t
    simp [TimeScale.circleMinus, TimeScale.mu_reals]
  have hi : integrand TimeScale.reals z (fun t => 1 - Complex.exp (-(t : ℂ))) =
      fun t : ℝ => Complex.exp (-z * t) - Complex.exp (-(z+1) * t) := by
    funext t
    simp only [integrand, he, TimeScale.sigma_reals, TimeScale.reals_deltaExp_const, sub_zero,
      sub_mul, one_mul, ← Complex.exp_add]
    congr 2
    ring
  rw [laplaceIntegral, hi, TimeScale.deltaMeasure_reals, integral_Ici_eq_integral_Ioi,
    integral_sub (integrableOn_exp_mul_complex_Ioi h₀ 0) (integrableOn_exp_mul_complex_Ioi h₁ 0),
    integral_exp_mul_complex_Ioi h₀, integral_exp_mul_complex_Ioi h₁]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, witness]
  field_simp [hn₀, hn₁]
  ring

/-- Regressivity for a constant spectral parameter on the integer scale. -/
theorem integer_regressive_iff (z : ℂ) :
    TimeScale.integers.IsRegressive (fun _ => z) ↔ z ≠ -1 := by
  constructor
  · rintro hr rfl
    have h := hr.one_add_mu_smul_ne_zero integer_zero
    simp [integer_mu integer_zero] at h
  · intro hz
    rw [TimeScale.isRegressive_const_iff]
    intro t ht
    simp only [integer_mu (TimeScale.integers.kappa_subset ht), one_smul]
    exact fun h => hz (eq_neg_of_add_eq_zero_right h)

/-- The spectral integrand whose residues are summed in Theorem 1.4. -/
def integerSpectralProduct (n : ℕ) (z : ℂ) : ℂ :=
  TimeScale.integers.deltaExp (fun _ => z) n 0 * witness z

private theorem spectral_eq {z : ℂ} (hz : z ≠ -1) (n : ℕ) :
    integerSpectralProduct n z = (1+z)^n * witness z := by
  have h : 1+z ≠ 0 := fun e => hz (eq_neg_of_add_eq_zero_right e)
  have he := TimeScale.integers_deltaExp_const h (m := 0) (n := (n : ℤ)) (by positivity)
  simpa [integerSpectralProduct] using congrArg (· * witness z) he

/-- The simple-pole coefficient at the only regressive pole is one at every sample. -/
theorem witness_residue_zero (n : ℕ) :
    Tendsto (fun z : ℂ => z * integerSpectralProduct n z) (𝓝[≠] 0) (𝓝 1) := by
  apply ((regressive_residue n).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin, (eventually_ne_nhds (show (0 : ℂ) ≠ -1 by norm_num)
    ).filter_mono nhdsWithin_le_nhds] with z h₀ h₁
  rw [spectral_eq h₁]
  exact (cancel_simple_pole n z h₀).symm

/-- The omitted coefficient is -1 at the origin and zero at every later sample.
Only punctured values of the AFTS exponential enter this residue. -/
theorem witness_residue_neg_one (n : ℕ) :
    Tendsto (fun z : ℂ => (z+1) * integerSpectralProduct n z) (𝓝[≠] (-1))
      (𝓝 (if n = 0 then -1 else 0)) := by
  have hc : ContinuousAt (fun z : ℂ => (1+z)^n / z) (-1) := by fun_prop (disch := norm_num)
  have he : (1 + (-1 : ℂ))^n / (-1) = if n = 0 then -1 else 0 := by cases n <;> simp
  rw [← he]
  apply (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hn : z ≠ -1 := hz
  have h : z+1 ≠ 0 := fun e => hn (eq_neg_of_add_eq_zero_left e)
  rw [spectral_eq hn]
  by_cases h₀ : z = 0
  · simp [h₀, witness]
  · unfold witness
    field_simp [h, h₀]

def delayedStep (t : ℝ) : ℂ := if t = 0 then 0 else 1

private theorem integer_node (n : ℕ) : node TimeScale.integers n = n := by
  induction n with
  | zero => simp [node]
  | succ n ih => simpa [node, ih] using TimeScale.sigma_integers (n : ℤ)

/-- Adding the two residues gives the delayed step at every nonnegative integer. -/
theorem witness_residue_sum (n : ℕ) :
    1 + (if n = 0 then -1 else 0 : ℂ) = delayedStep (node TimeScale.integers n) := by
  cases n <;> simp [delayedStep, integer_node]
  positivity

private theorem integer_integral_bounded {f : ℝ → ℂ} (hf : ∀ t, ‖f t‖ ≤ 1)
    {z : ℂ} (hz : 1 < ‖1+z‖) :
    laplaceIntegral TimeScale.integers f z = transform (fun _ => 1) z (f ∘ node TimeScale.integers) := by
  have hg (n : ℕ) : growth (step TimeScale.integers) 0 n = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [growth, ih]
  have data : TypeIIData TimeScale.integers f 1 1 0 1 :=
    data_of_sample_bound integer_zero zero_lt_one (fun _ ht => (integer_mu ht).ge)
      (fun _ ht => (integer_mu ht).le) le_rfl zero_le_one (fun n => by simpa [hg] using hf _)
  rw [laplaceIntegral_eq_transform data (by simpa using hz)]
  rw [show step TimeScale.integers = fun _ => 1 from funext fun n => integer_mu (node_mem _ integer_zero n)]

/-- The corrected inverse has transform F on its entire unit-grid exterior. -/
theorem witness_integer_transform {z : ℂ} (hz : 1 < ‖1+z‖) :
    laplaceIntegral TimeScale.integers delayedStep z = witness z := by
  have hs : delayedStep ∘ node TimeScale.integers = delay (fun _ => 1) := by
    funext n
    cases n <;> simp [integer_node, delayedStep, delay]
    positivity
  have h₀ : z ≠ 0 := by rintro rfl; simp at hz
  have h₁ : 1+z ≠ 0 := by intro e; rw [e, norm_zero] at hz; linarith
  have hw : ‖(1+z)⁻¹‖ < 1 := by simpa using inv_lt_one_of_one_lt₀ hz
  rw [integer_integral_bounded (f := delayedStep) (fun t => by unfold delayedStep; split <;> simp) hz,
    hs, unit_transform, series]
  exact (delayed_step_sum h₀ h₁ hw).tsum_eq

/-- At z = 2, inside Re z > 1, the regressive-only inverse fails the conclusion. -/
theorem theorem_1_4_counterexample :
    laplaceIntegral TimeScale.integers (fun _ => 1) 2 = 1/2 ∧
    laplaceIntegral TimeScale.integers delayedStep 2 = witness 2 ∧
    laplaceIntegral TimeScale.integers (fun _ => 1) 2 ≠ witness 2 := by
  have hz : 1 < ‖1 + (2 : ℂ)‖ := by
    norm_num [← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_add]
  have h : laplaceIntegral TimeScale.integers (fun _ => 1) 2 = 1/2 := by
    rw [integer_integral_bounded (fun _ => by simp) hz]
    exact inversion_mismatch.1
  exact ⟨h, witness_integer_transform hz, by rw [h]; norm_num [witness]⟩

/-- Figure 3's reverse substitution cannot be a map of transform functions.
On the unit grid the one-step factor is 1/(1+x); absorbing it into the
rational part gives the very same function, with a different classical value
at x=1 after the prescribed reverse substitution. -/
theorem shadow_reverse_ambiguous :
    ¬ ∃ R : ({x : ℝ // 0 < x} → ℝ) → ℝ,
      R (fun x => 1/(x:ℝ)^3) = 1 ∧
      R (fun x => ((1+(x:ℝ))/(x:ℝ)^3) * (1+(x:ℝ))⁻¹) = 2*Real.exp (-1) := by
  rintro ⟨R,h₁,h₂⟩
  have eqn : (fun x : {x : ℝ // 0 < x} => ((1+(x:ℝ))/(x:ℝ)^3) * (1+(x:ℝ))⁻¹) =
      (fun x : {x : ℝ // 0 < x} => 1/(x:ℝ)^3) := by
    funext x
    have hx := x.property
    field_simp
  rw [eqn, h₁, Real.exp_neg] at h₂
  have hp : Real.exp 1 ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hp] at h₂
  linarith [Real.add_one_lt_exp (by norm_num : (1:ℝ) ≠ 0)]

/-- A bounded unit-grid signal outside the finite-pole delay prescription
(Section 2). Its transform is w exp(w), w=1/(1+z). -/
theorem factorialSignal_transform (z : ℂ) (hz : z ≠ -1) :
    let f := fun t : ℝ => ((⌊t⌋₊.factorial : ℂ))⁻¹
    z ∈ convergenceDomain TimeScale.integers f ∧
      laplaceIntegral TimeScale.integers f z = (1+z)⁻¹ * Complex.exp ((1+z)⁻¹) := by
  dsimp only
  let T := TimeScale.integers
  have nodes (n : ℕ) : node T n = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [node, ih]
      exact_mod_cast TimeScale.sigma_integers (n:ℤ)
  have steps : step T = fun _ => 1 := funext fun n => integer_mu (node_mem _ integer_zero n)
  let w := (1+z)⁻¹
  have hs : HasSum (term (step T) z ((fun t : ℝ => ((⌊t⌋₊.factorial : ℂ))⁻¹) ∘ node T))
      (w * Complex.exp w) := by
    rw [Complex.exp_eq_exp_ℂ]
    convert (NormedSpace.expSeries_div_hasSum_exp w).mul_left w using 1
    funext n
    simp [term, steps, congrFun steps n, unit_kernel, nodes, w, pow_succ, div_eq_mul_inv, mul_comm, mul_left_comm]
  have reg := (integer_regressive_iff z).2 hz
  have bridge := integral_of_summable_terms T integer_zero _ zero_lt_one
    (fun _ ht => (integer_mu ht).ge) reg hs.summable.norm
  exact ⟨⟨reg, bridge.1⟩, bridge.2.1.symm.trans hs.tsum_eq⟩

end
end LaplaceRevisited.AFTS
