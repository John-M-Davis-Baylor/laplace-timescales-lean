import LaplaceAFTS
import LaplaceRevisited.Holomorphic
import LaplaceRevisited.Recovery

/-! The three assertions in Theorem 1.2, for the AFTS unilateral delta integral. -/

namespace LaplaceRevisited.AFTS
open Set MeasureTheory Filter Bornology
open scoped Topology
noncomputable section

def laplaceIntegral (T : TimeScale) (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in Ici 0, integrand T z f t ∂T.deltaMeasure

/-- The standing graininess and type II assumptions, restricted to the
nonnegative half of the time scale for the bound on the signal. -/
structure TypeIIData (T : TimeScale) (f : ℝ → ℂ) (d H c M : ℝ) : Prop where
  zero_mem : (0 : ℝ) ∈ T
  d_pos : 0 < d
  lower : ∀ t ∈ T, d ≤ T.μ t
  upper : ∀ t ∈ T, T.μ t ≤ H
  c_nonneg : 0 ≤ c
  M_nonneg : 0 ≤ M
  growth_bound : ∀ t ∈ T, 0 ≤ t → ‖f t‖ ≤ M * T.deltaExpReal (fun _ => c) t 0

variable {T : TimeScale} {f : ℝ → ℂ} {d H c M : ℝ}

theorem sampled_growth (h : TypeIIData T f d H c M) (n : ℕ) :
    ‖(f ∘ node T) n‖ ≤ M * growth (step T) c n := by
  have mono : Monotone (node T) := monotone_nat_of_le_succ fun k => T.le_sigma (node T k)
  rw [growth_eq_deltaExpReal T h.zero_mem h.c_nonneg]
  exact h.growth_bound _ (node_mem T h.zero_mem n) (mono (Nat.zero_le n))

theorem laplaceIntegral_eq_transform (h : TypeIIData T f d H c M) {z : ℂ}
    (hz : 1 + d*c < ‖1 + (d : ℂ)*z‖) :
    laplaceIntegral T f z = transform (step T) z (f ∘ node T) :=
  (theorem_1_1 T h.zero_mem f h.d_pos h.lower h.upper h.c_nonneg h.M_nonneg hz h.growth_bound).2.1.symm

/-- Part (1). The equality with the series holds throughout a neighborhood of z. -/
theorem theorem_1_2_analytic (h : TypeIIData T f d H c M) {z : ℂ}
    (hz : 1 + d*c < ‖1 + (d : ℂ)*z‖) : AnalyticAt ℂ (laplaceIntegral T f) z := by
  have han := transform_analytic h.d_pos (fun n => h.lower _ (node_mem T h.zero_mem n))
    (fun n => h.upper _ (node_mem T h.zero_mem n)) h.c_nonneg h.M_nonneg hz (sampled_growth h)
  apply han.congr
  have hcont : Continuous (fun w : ℂ => ‖1 + (d : ℂ)*w‖) := by fun_prop
  filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds hz] with w hw
  exact (laplaceIntegral_eq_transform h hw).symm

/-- The separated-exterior version of part (2), with a bound independent of z. -/
theorem theorem_1_2_separated_bound (h : TypeIIData T f d H c M) {r : ℝ}
    (hr : 1 + d*c < r) {z : ℂ} (hz : r ≤ ‖1 + (d : ℂ)*z‖) :
    ‖laplaceIntegral T f z‖ ≤ H*M*(1 - (1+d*c)/r)⁻¹ := by
  rw [laplaceIntegral_eq_transform h (hr.trans_le hz)]
  exact separated_transform_bound h.d_pos (fun n => h.lower _ (node_mem T h.zero_mem n))
    (fun n => h.upper _ (node_mem T h.zero_mem n)) h.c_nonneg h.M_nonneg hr (sampled_growth h) z hz

theorem eventually_hilger_exterior (hd_pos : 0 < d) (c : ℝ) :
    ∀ᶠ z : ℂ in cobounded ℂ, 1 + d*c < ‖1 + (d : ℂ)*z‖ := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hext : Tendsto (fun z : ℂ => ‖1 + (d : ℂ)*z‖) (cobounded ℂ) atTop :=
    tendsto_norm_cobounded_atTop.comp ((tendsto_const_add_cobounded (1 : ℂ)).comp
      (tendsto_mul_left_cobounded hd))
  exact hext.eventually_gt_atTop (1+d*c)

theorem integral_eventually_eq_series (h : TypeIIData T f d H c M) :
    laplaceIntegral T f =ᶠ[cobounded ℂ] (fun z => transform (step T) z (f ∘ node T)) := by
  filter_upwards [eventually_hilger_exterior h.d_pos c] with z hz
  exact laplaceIntegral_eq_transform h hz

/-- Part (3). The filter is complex infinity, so the limit includes every direction. -/
theorem theorem_1_2_at_infinity (h : TypeIIData T f d H c M) :
    Tendsto (laplaceIntegral T f) (cobounded ℂ) (𝓝 0) := by
  have hl (n : ℕ) := h.lower _ (node_mem T h.zero_mem n)
  have hg := expBound_of_typeII (fun n => T.mu_nonneg (node T n))
    (fun n => h.upper _ (node_mem T h.zero_mem n)) h.c_nonneg h.M_nonneg (sampled_growth h)
  have hlim := (transform_at_infinity h.d_pos hl hg).comp (tendsto_inv₀_cobounded' (α := ℂ))
  have hs : Tendsto (fun z : ℂ => transform (step T) z (f ∘ node T)) (cobounded ℂ) (𝓝 0) := by
    simpa only [Function.comp_def, inv_inv] using hlim
  exact hs.congr' (integral_eventually_eq_series h).symm

/-- A real signal on the AFTS integer scale, equal to 2^n at each nonnegative sample. -/
def integerSignal (t : ℝ) : ℂ := (TimeScale.integers.deltaExpReal (fun _ => 1) t 0 : ℂ)

theorem integer_zero : (0 : ℝ) ∈ TimeScale.integers := by
  simpa using TimeScale.intCast_mem_integers 0

theorem integer_mu {t : ℝ} (ht : t ∈ TimeScale.integers) : TimeScale.integers.μ t = 1 := by
  obtain ⟨k, rfl⟩ := ht
  exact TimeScale.mu_integers k

/-- The counterexample satisfies the type II bound with equality on the entire scale. -/
theorem integerSignal_norm {t : ℝ} (ht : t ∈ TimeScale.integers) :
    ‖integerSignal t‖ = TimeScale.integers.deltaExpReal (fun _ => 1) t 0 := by
  have hp : TimeScale.integers.IsPosRegressive (fun _ => 1) :=
    ⟨TimeScale.integers.isRdContinuous_const _, fun s _ => by
      simpa only [mul_one] using add_pos_of_pos_of_nonneg zero_lt_one (TimeScale.integers.mu_nonneg s)⟩
  exact (Complex.norm_real _).trans (Real.norm_of_nonneg
    (TimeScale.integers.deltaExpReal_pos hp ht integer_zero).le)

theorem integerSignal_data : TypeIIData TimeScale.integers integerSignal 1 1 1 1 :=
  ⟨integer_zero, zero_lt_one, fun _ ht => (integer_mu ht).ge, fun _ ht => (integer_mu ht).le,
   zero_le_one, zero_le_one, fun t ht _ => by rw [integerSignal_norm ht, one_mul]⟩

private theorem integerIntegral_eq_series {z : ℂ} (hz : 2 < ‖1+z‖) :
    laplaceIntegral TimeScale.integers integerSignal z = transform (fun _ => 1) z (fun n => (2:ℂ)^n) := by
  have hs : step TimeScale.integers = fun _ => 1 :=
    funext fun n => integer_mu (node_mem _ integer_zero n)
  have hg (n : ℕ) : growth (fun _ => 1) 1 n = (2:ℝ)^n := by
    induction n with
    | zero => simp [growth]
    | succ n ih => rw [growth, ih, pow_succ]; norm_num
  have hf : integerSignal ∘ node TimeScale.integers = fun n => (2:ℂ)^n := by
    funext n
    simp only [Function.comp_apply, integerSignal, ← growth_eq_deltaExpReal _ integer_zero zero_le_one,
      hs, hg, Complex.ofReal_pow, Complex.ofReal_ofNat]
  rw [laplaceIntegral_eq_transform integerSignal_data (by simpa [one_add_one_eq_two] using hz), hs, hf]

/-- Closed form of the counterexample throughout its complex convergence domain. -/
theorem integerIntegral_eq_inv {z : ℂ} (hz : 2 < ‖1+z‖) :
    laplaceIntegral TimeScale.integers integerSignal z = (z-1)⁻¹ := by
  have hpos : 0 < ‖1+z‖ := lt_trans (by norm_num) hz
  have hn := norm_pos_iff.mp hpos
  have hgeom : ‖(2:ℂ)*(1+z)⁻¹‖ < 1 := by
    rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_lt_one hpos]
    simpa using hz
  rw [integerIntegral_eq_series hz, unit_transform, series, (exponential_sum _ _ hgeom).tsum_eq]
  have hz1 : z - 1 ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he] at hz
    norm_num at hz
  have he : 1 - (2:ℂ)*(1+z)⁻¹ = (z-1)/(1+z) := by field_simp [hn]; ring
  rw [he, inv_div]
  field_simp [hz1, hn]

/-- Part (2) fails already on the positive real ray of the integer-scale domain. -/
theorem theorem_1_2_unbounded (B : ℝ) : ∃ z : ℝ, 1 < z ∧
    2 < ‖1 + (z:ℂ)‖ ∧ B < ‖laplaceIntegral TimeScale.integers integerSignal z‖ := by
  obtain ⟨z, hz, hB⟩ := unbounded_on_domain B
  have he : 2 < ‖1 + (z:ℂ)‖ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  exact ⟨z, hz, he, (integerIntegral_eq_series he).symm ▸ hB⟩

end
end LaplaceRevisited.AFTS
