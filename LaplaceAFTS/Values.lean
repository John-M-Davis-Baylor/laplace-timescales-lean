import LaplaceAFTS.Properties
import LaplaceRevisited.FinalValue

/-! The initial and final value formulas of Davis et al., Theorem 1.3. -/

namespace LaplaceRevisited.AFTS
open Set MeasureTheory Filter Bornology
open scoped Topology
noncomputable section

variable {T : TimeScale} {f : ℝ → ℂ} {d H c M : ℝ} {L V : ℂ}

/-- The initial value for a signal of exponential type II, in every complex direction. -/
theorem theorem_1_3_initial (h : TypeIIData T f d H c M) :
    Tendsto (fun z : ℂ => z * laplaceIntegral T f z) (cobounded ℂ) (𝓝 (f 0)) := by
  have hL (n : ℕ) := h.lower _ (node_mem T h.zero_mem n)
  have hg := expBound_of_typeII (fun n => T.mu_nonneg (node T n))
    (fun n => h.upper _ (node_mem T h.zero_mem n)) h.c_nonneg h.M_nonneg (sampled_growth h)
  have hi := (initial_value h.d_pos hL hg).comp (tendsto_inv₀_cobounded' (α := ℂ))
  have hs : Tendsto (fun z : ℂ => z * transform (step T) z (f ∘ node T))
      (cobounded ℂ) (𝓝 (f 0)) := by simpa only [Function.comp_def, inv_inv, node] using hi
  apply hs.congr'
  filter_upwards [integral_eventually_eq_series h] with z hz
  exact congrArg (z * ·) hz.symm

/-- The forward jumps from zero reach every nonnegative time-scale point. -/
theorem exists_node_eq (h₀ : (0 : ℝ) ∈ T) (hd : 0 < d)
    (hl : ∀ t ∈ T, d ≤ T.μ t) {t : ℝ} (ht : t ∈ T) (ht₀ : 0 ≤ t) :
    ∃ n, node T n = t := by
  have ht' : t ∈ ⋃ n, Ico (node T n) (node T (n+1)) := by
    rw [cells_cover T hd (fun n => hl _ (node_mem T h₀ n))]
    exact ht₀
  obtain ⟨n, hn⟩ := mem_iUnion.mp ht'
  exact ⟨n, hn.1.eq_of_not_lt fun hlt => (not_lt_of_ge (T.sigma_le_of_lt ht hlt)) hn.2⟩

/-- This also covers a time scale with a first point, where ρ(t) = t. -/
theorem discrete_cont {E : Type*} [TopologicalSpace E] (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t) (f : ℝ → E) :
    ContinuousOn f (T : Set ℝ) := by
  intro t ht
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (Ioo_mem_nhds (show t-d < t by linarith) (show t < t+d by linarith))] with u hu hgap
  suffices u = t by simp [this]
  rcases lt_trichotomy u t with h | h | h
  · have hσ := T.sigma_le_of_lt ht h
    have hμ := hl u hu
    change d ≤ T.σ u - u at hμ
    linarith [hgap.1]
  · exact h
  · have hσ := T.sigma_le_of_lt hu h
    have hμ := hl t ht
    change d ≤ T.σ t - t at hμ
    linarith [hgap.2]

theorem data_of_sample_bound (h₀ : (0 : ℝ) ∈ T) (hd : 0 < d)
    (hl : ∀ t ∈ T, d ≤ T.μ t) (hu : ∀ t ∈ T, T.μ t ≤ H) (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hb : ∀ n, ‖f (node T n)‖ ≤ M * growth (step T) c n) : TypeIIData T f d H c M := by
  refine ⟨h₀, hd, hl, hu, hc, hM, fun t ht ht₀ => ?_⟩
  obtain ⟨n, rfl⟩ := exists_node_eq h₀ hd hl ht ht₀
  simpa only [growth_eq_deltaExpReal T h₀ hc] using hb n

/-- Convergence of the finite AFTS integrals at even one regressive frequency
already forces an exponential bound on the samples. -/
private theorem expBound_of_convergent_integrals (h₀ : (0 : ℝ) ∈ T) (hd : 0 < d)
    (hl : ∀ t ∈ T, d ≤ T.μ t) (hu : ∀ t ∈ T, T.μ t ≤ H) {a F : ℂ}
    (hr : T.IsRegressive (fun _ => a))
    (hF : Tendsto (fun n => T.deltaIntegral (integrand T a f) 0 (node T n)) atTop (𝓝 F)) :
    ExpBound (f ∘ node T) := by
  let S (n : ℕ) := ∑ j ∈ Finset.range n, term (step T) a (f ∘ node T) j
  have hS : Tendsto S atTop (𝓝 F) :=
    hF.congr (fun n => (partialSum_eq_deltaIntegral T h₀ hr f n).symm)
  obtain ⟨B,hB⟩ := hS.norm.bddAbove_range
  have bound (n : ℕ) : ‖S n‖ ≤ B := hB ⟨n,rfl⟩
  have hB₀ := (norm_nonneg (S 0)).trans (bound 0)
  have ht (n : ℕ) : ‖term (step T) a (f ∘ node T) n‖ ≤ 2*B := by
    have eq : term (step T) a (f ∘ node T) n = S (n+1) - S n := by simp [S, Finset.sum_range_succ]
    rw [eq]
    linarith [norm_sub_le (S (n+1)) (S n), bound n, bound (n+1)]
  let A := 1 + H * ‖a‖
  have hH : 0 ≤ H := (T.mu_nonneg 0).trans (hu 0 h₀)
  have hA : 1 ≤ A := le_add_of_nonneg_right (mul_nonneg hH (norm_nonneg a))
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hK (n : ℕ) : 1 ≤ ‖kernel (step T) a n‖ * A^n := by
    induction n with
    | zero => simp [kernel]
    | succ n ih =>
      have hn := node_mem T h₀ n
      have hp : 0 < ‖1 + (step T n : ℂ)*a‖ := norm_pos_iff.mpr (by
        simpa only [Complex.real_smul, step] using hr.one_add_mu_smul_ne_zero hn)
      have hu' : ‖1 + (step T n : ℂ)*a‖ ≤ A := by
        apply (norm_add_le _ _).trans
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (T.mu_nonneg _)]
        exact add_le_add (le_refl 1) (mul_le_mul_of_nonneg_right (hu _ hn) (norm_nonneg a))
      rw [kernel, norm_div, pow_succ, div_mul_eq_mul_div, le_div_iff₀ hp, one_mul]
      calc
        _ ≤ A := hu'
        _ ≤ (‖kernel (step T) a n‖ * A^n) * A := by simpa using mul_le_mul_of_nonneg_right ih hA₀
        _ = _ := by ring
  refine ⟨2*B/d*A, A, by positivity, hA, fun n => ?_⟩
  have hm : d ≤ step T n := hl _ (node_mem T h₀ n)
  have hstep := ht n
  simp only [term, norm_mul, Complex.norm_real, Real.norm_of_nonneg (T.mu_nonneg _)] at hstep
  have hbound : d * ‖(f ∘ node T) n‖ ≤ 2*B * A^(n+1) := calc
    _ ≤ step T n * ‖(f ∘ node T) n‖ := mul_le_mul_of_nonneg_right hm (norm_nonneg _)
    _ ≤ (step T n * ‖(f ∘ node T) n‖) * (‖kernel (step T) a (n+1)‖ * A^(n+1)) := by
      simpa using mul_le_mul_of_nonneg_left (hK (n+1))
        (mul_nonneg (T.mu_nonneg (node T n)) (norm_nonneg ((f ∘ node T) n)))
    _ = (step T n * ‖(f ∘ node T) n‖ * ‖kernel (step T) a (n+1)‖) * A^(n+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hstep (pow_nonneg hA₀ _)
  calc
    ‖(f ∘ node T) n‖ ≤ 2*B * A^(n+1)/d := (le_div_iff₀ hd).2 (by simpa [mul_comm] using hbound)
    _ = _ := by rw [pow_succ]; ring

/-- Existence of one regressive improper transform gives a type II bound. -/
theorem typeIIData_of_convergence (h₀ : (0 : ℝ) ∈ T) (hd : 0 < d)
    (hl : ∀ t ∈ T, d ≤ T.μ t) (hu : ∀ t ∈ T, T.μ t ≤ H) {a F : ℂ}
    (hr : T.IsRegressive (fun _ => a))
    (hF : Tendsto (fun n => T.deltaIntegral (integrand T a f) 0 (node T n)) atTop (𝓝 F)) :
    ∃ c M, TypeIIData T f d H c M := by
  obtain ⟨M,A,hM,hA,hb⟩ := expBound_of_convergent_integrals h₀ hd hl hu hr hF
  have hA₀ := zero_le_one.trans hA
  have hc := div_nonneg hA₀ hd.le
  refine ⟨_, _, data_of_sample_bound h₀ hd hl hu hc hM ?_⟩
  intro n
  apply (hb n).trans (mul_le_mul_of_nonneg_left _ hM)
  induction n with
  | zero => simp [growth]
  | succ n ih =>
    rw [pow_succ, growth]
    have h := mul_le_mul_of_nonneg_right (hl _ (node_mem T h₀ n)) hc
    have he : d*(A/d) = A := by field_simp
    exact mul_le_mul ih (by linarith) hA₀ (growth_nonneg (fun j => T.mu_nonneg _) hc n)

/-- The initial value also follows under the printed assumption that the
improper transform exists at a regressive frequency. -/
theorem theorem_1_3_initial_of_convergence (h₀ : (0 : ℝ) ∈ T) (hd : 0 < d)
    (hl : ∀ t ∈ T, d ≤ T.μ t) (hu : ∀ t ∈ T, T.μ t ≤ H) {a F : ℂ}
    (hr : T.IsRegressive (fun _ => a))
    (hF : Tendsto (fun n => T.deltaIntegral (integrand T a f) 0 (node T n)) atTop (𝓝 F)) :
    Tendsto (fun z : ℂ => z * laplaceIntegral T f z) (cobounded ℂ) (𝓝 (f 0)) := by
  obtain ⟨c, M, data⟩ := typeIIData_of_convergence h₀ hd hl hu hr hF
  exact theorem_1_3_initial data

/-- The natural absolute-convergence domain of the AFTS integral. -/
def convergenceDomain (T : TimeScale) (f : ℝ → ℂ) : Set ℂ :=
  {z | T.IsRegressive (fun _ => z) ∧ IntegrableOn (integrand T z f) (Ici 0) T.deltaMeasure}

theorem samples_tendsto (h₀ : (0 : ℝ) ∈ T) (hd : 0 < d)
    (hl : ∀ t ∈ T, d ≤ T.μ t) (hf : Tendsto f (atTop ⊓ 𝓟 (T : Set ℝ)) (𝓝 L)) :
    Tendsto (f ∘ node T) atTop (𝓝 L) := by
  have mono : Monotone (node T) := monotone_nat_of_le_succ fun n => T.le_sigma (node T n)
  apply hf.comp (tendsto_inf.mpr ⟨mono.tendsto_atTop_atTop ?_, tendsto_principal.mpr
    (Eventually.of_forall (node_mem T h₀))⟩)
  intro b
  have hc : max 0 b ∈ ⋃ n, Ico (node T n) (node T (n+1)) := by
    rw [cells_cover T hd (fun n => hl _ (node_mem T h₀ n))]
    exact le_max_left (0 : ℝ) b
  obtain ⟨n, _, hn⟩ := mem_iUnion.mp hc
  exact ⟨n+1, (le_max_right 0 b).trans hn.le⟩

/-- A time-domain limit supplies a type II bound with growth constant zero,
putting every positive real frequency in the actual convergence domain. -/
private theorem bounded_data (h₀ : (0 : ℝ) ∈ T) (hd : 0 < d)
    (hl : ∀ t ∈ T, d ≤ T.μ t) (hu : ∀ t ∈ T, T.μ t ≤ H)
    (hf : Tendsto f (atTop ⊓ 𝓟 (T : Set ℝ)) (𝓝 L)) : ∃ B, TypeIIData T f d H 0 B := by
  have hs := samples_tendsto h₀ hd hl hf
  obtain ⟨B,hB⟩ := hs.norm.bddAbove_range
  have hb (n : ℕ) : ‖f (node T n)‖ ≤ B := hB ⟨n,rfl⟩
  refine ⟨B,data_of_sample_bound h₀ hd hl hu le_rfl ((norm_nonneg _).trans (hb 0)) ?_⟩
  have hg (n : ℕ) : growth (step T) 0 n = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [growth, ih]
  simpa only [hg, mul_one] using hb

private theorem real_exterior {s d : ℝ} (hd : 0 < d) (hs : 0 < s) :
    1+d*0 < ‖1+(d : ℂ)*(s : ℂ)‖ := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  linarith [mul_pos hd hs]

theorem positive_mem_convergenceDomain (h₀ : (0 : ℝ) ∈ T) (hd : 0 < d)
    (hl : ∀ t ∈ T, d ≤ T.μ t) (hu : ∀ t ∈ T, T.μ t ≤ H)
    (hf : Tendsto f (atTop ⊓ 𝓟 (T : Set ℝ)) (𝓝 L)) {s : ℝ} (hs : 0 < s) :
    (s : ℂ) ∈ convergenceDomain T f := by
  obtain ⟨B,h⟩ := bounded_data h₀ hd hl hu hf
  exact ⟨regressive_of_domain T hd hl le_rfl (real_exterior hd hs),
    (theorem_1_1 T h₀ f hd hl hu le_rfl h.M_nonneg (real_exterior hd hs) h.growth_bound).1⟩

/-- A time limit alone gives the final-value limit along the positive real axis. -/
theorem theorem_1_3_final_real (h₀ : (0 : ℝ) ∈ T) (hd : 0 < d)
    (hl : ∀ t ∈ T, d ≤ T.μ t) (hu : ∀ t ∈ T, T.μ t ≤ H)
    (hf : Tendsto f (atTop ⊓ 𝓟 (T : Set ℝ)) (𝓝 L)) :
    Tendsto (fun s : ℝ => (s : ℂ) * laplaceIntegral T f s) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨B,h⟩ := bounded_data h₀ hd hl hu hf
  apply (final_value hd (fun n => hl _ (node_mem T h₀ n)) (samples_tendsto h₀ hd hl hf)).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact congrArg ((s : ℂ) * ·) (laplaceIntegral_eq_transform h (real_exterior hd hs)).symm

/-- The paper's qualification “when the limits exist”: a complex limit
within the punctured convergence domain must equal the time-domain limit. -/
theorem theorem_1_3_final (h₀ : (0 : ℝ) ∈ T) (hd : 0 < d)
    (hl : ∀ t ∈ T, d ≤ T.μ t) (hu : ∀ t ∈ T, T.μ t ≤ H)
    (hf : Tendsto f (atTop ⊓ 𝓟 (T : Set ℝ)) (𝓝 L))
    (hz : Tendsto (fun z : ℂ => z * laplaceIntegral T f z)
      (𝓝[convergenceDomain T f \ {0}] 0) (𝓝 V)) : L = V := by
  have ray : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 0) (𝓝[convergenceDomain T f \ {0}] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ⟨positive_mem_convergenceDomain h₀ hd hl hu hf hs, by
        simpa using (show s ≠ 0 from ne_of_gt hs)⟩
  exact tendsto_nhds_unique (theorem_1_3_final_real h₀ hd hl hu hf) (hz.comp ray)

end
end LaplaceRevisited.AFTS
