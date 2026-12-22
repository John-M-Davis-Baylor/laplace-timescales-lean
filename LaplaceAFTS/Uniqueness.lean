import LaplaceAFTS.Values

/-! Theorem 1.5 of Davis et al., p. 1300. The unilateral AFTS transform
determines every nonnegative sample under the standing graininess bounds. -/

namespace LaplaceRevisited.AFTS
open Set MeasureTheory Filter Bornology
open scoped Topology
noncomputable section

variable {T : TimeScale} {f g : ℝ → ℂ} {d H : ℝ}

/-- A right-scattered point carries its graininess as singleton delta mass. -/
theorem deltaMeasure_singleton_of_scattered {t : ℝ} (ht : T.IsRightScattered t) :
    T.deltaMeasure {t} = ENNReal.ofReal (T.μ t) := by
  have h := congrArg (fun m : Measure ℝ => m {t}) (T.deltaMeasure_restrict_Ico_sigma ht)
  have hs : ({t} : Set ℝ) ⊆ Ico t (T.σ t) := singleton_subset_iff.mpr ⟨le_rfl, ht.2⟩
  simpa [Measure.restrict_apply, inter_eq_left.mpr hs, smul_apply] using h

/-- Delta-a.e. equality on the half-line is exactly pointwise equality on its
time-scale points whenever each such point has positive graininess. -/
theorem ae_eq_iff_eqOn_nonnegative
    (hp : ∀ t ∈ T, 0 ≤ t → 0 < T.μ t) :
    (f =ᵐ[T.deltaMeasure.restrict (Ici 0)] g) ↔ EqOn f g ((T : Set ℝ) ∩ Ici 0) := by
  constructor
  · intro heq t ht
    by_contra hne
    have hbad : ({t} : Set ℝ) ⊆ {x | ¬ f x = g x} := singleton_subset_iff.mpr hne
    have hzero := measure_mono_null hbad (ae_iff.mp heq)
    have hs : ({t} : Set ℝ) ⊆ Ici 0 := singleton_subset_iff.mpr ht.2
    have hpos := hp t ht.1 ht.2
    rw [Measure.restrict_apply (measurableSet_singleton t), inter_eq_left.mpr hs,
      deltaMeasure_singleton_of_scattered ((T.isRightScattered_iff_mu_pos ht.1).mpr hpos)] at hzero
    exact (ENNReal.ofReal_pos.mpr hpos).ne' hzero
  · intro heq
    filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure,
      ae_restrict_mem (μ := T.deltaMeasure) measurableSet_Ici] with t ht hpos
    exact heq ⟨ht, hpos⟩

private theorem samples_expBound {c M : ℝ} (h : TypeIIData T f d H c M) :
    ExpBound (f ∘ node T) :=
  expBound_of_typeII (fun n => T.mu_nonneg _) (fun n => h.upper _ (node_mem T h.zero_mem n))
    h.c_nonneg h.M_nonneg (sampled_growth h)

/-- For type II signals, agreement at all sufficiently large complex frequencies
already determines the entire nonnegative time-scale signal. -/
theorem theorem_1_5_of_typeII {cf Mf cg Mg : ℝ} (hf : TypeIIData T f d H cf Mf)
    (hg : TypeIIData T g d H cg Mg)
    (heq : laplaceIntegral T f =ᶠ[cobounded ℂ] laplaceIntegral T g) :
    EqOn f g ((T : Set ℝ) ∩ Ici 0) := by
  have hs := (integral_eventually_eq_series hf).symm.trans
    (heq.trans (integral_eventually_eq_series hg))
  have equal_samples := transform_unique hf.d_pos (fun n => hf.lower _ (node_mem T hf.zero_mem n))
    (samples_expBound hf) (samples_expBound hg) (tendsto_inv₀_nhdsNE_zero.eventually hs)
  intro t ht
  obtain ⟨n, rfl⟩ := exists_node_eq hf.zero_mem hf.d_pos hf.lower ht.1 ht.2
  exact congrFun equal_samples n

private theorem eventually_mem_domain {c M : ℝ} (h : TypeIIData T f d H c M) :
    ∀ᶠ z in cobounded ℂ, z ∈ convergenceDomain T f := by
  filter_upwards [eventually_hilger_exterior h.d_pos c] with z hz
  exact ⟨regressive_of_domain T h.d_pos h.lower h.c_nonneg hz,
    (theorem_1_1 T h.zero_mem f h.d_pos h.lower h.upper h.c_nonneg h.M_nonneg hz h.growth_bound).1⟩

/-- Improper convergence for both signals at one regressive frequency supplies
the growth bounds. Equality is required on the common absolute-convergence domain. -/
theorem theorem_1_5_of_convergence (h₀ : (0 : ℝ) ∈ T) (hd : 0 < d)
    (hl : ∀ t ∈ T, d ≤ T.μ t) (hu : ∀ t ∈ T, T.μ t ≤ H)
    {a F G : ℂ} (hr : T.IsRegressive (fun _ => a))
    (hf : Tendsto (fun n => T.deltaIntegral (integrand T a f) 0 (node T n)) atTop (𝓝 F))
    (hg : Tendsto (fun n => T.deltaIntegral (integrand T a g) 0 (node T n)) atTop (𝓝 G))
    (heq : EqOn (laplaceIntegral T f) (laplaceIntegral T g)
      (convergenceDomain T f ∩ convergenceDomain T g)) :
    EqOn f g ((T : Set ℝ) ∩ Ici 0) := by
  obtain ⟨cf, Mf, df⟩ := typeIIData_of_convergence h₀ hd hl hu hr hf
  obtain ⟨cg, Mg, dg⟩ := typeIIData_of_convergence h₀ hd hl hu hr hg
  apply theorem_1_5_of_typeII df dg
  filter_upwards [eventually_mem_domain df, eventually_mem_domain dg] with z hz₁ hz₂
  exact heq ⟨hz₁, hz₂⟩

private theorem tendsto_partial_integrals (h₀ : (0 : ℝ) ∈ T) (hd : 0 < d)
    (hl : ∀ t ∈ T, d ≤ T.μ t) {a : ℂ} (ha : a ∈ convergenceDomain T f) :
    Tendsto (fun n => T.deltaIntegral (integrand T a f) 0 (node T n)) atTop
      (𝓝 (laplaceIntegral T f a)) := by
  have mono : Monotone (node T) := monotone_nat_of_le_succ fun n => T.le_sigma _
  have hcov : (⋃ n, Ico 0 (node T n)) = Ici 0 := by
    apply Subset.antisymm (iUnion_subset fun _ => Ico_subset_Ici_self)
    rw [← cells_cover T hd (fun n => hl _ (node_mem T h₀ n))]
    refine iUnion_subset fun n t ht => mem_iUnion.mpr ⟨n+1, ?_⟩
    exact ⟨(mono (Nat.zero_le n)).trans ht.1, ht.2⟩
  have hi : IntegrableOn (integrand T a f) (⋃ n, Ico 0 (node T n)) T.deltaMeasure :=
    hcov.symm ▸ ha.2
  have h := tendsto_setIntegral_of_monotone (fun n => measurableSet_Ico (b := node T n))
    (fun i j hij => Ico_subset_Ico le_rfl (mono hij)) hi
  rw [hcov] at h
  have hle (n : ℕ) : 0 ≤ node T n := mono (Nat.zero_le n)
  simpa only [T.deltaIntegral_of_le _ (hle _), laplaceIntegral] using h

/-- Theorem 1.5 for the AFTS delta integral on its genuine domain. A nonempty
common domain and agreement throughout it suffice for pointwise uniqueness. -/
theorem theorem_1_5 (h₀ : (0 : ℝ) ∈ T) (hd : 0 < d)
    (hl : ∀ t ∈ T, d ≤ T.μ t) (hu : ∀ t ∈ T, T.μ t ≤ H)
    (dom : (convergenceDomain T f ∩ convergenceDomain T g).Nonempty)
    (heq : EqOn (laplaceIntegral T f) (laplaceIntegral T g)
      (convergenceDomain T f ∩ convergenceDomain T g)) :
    EqOn f g ((T : Set ℝ) ∩ Ici 0) := by
  obtain ⟨a, hf, hg⟩ := dom
  exact theorem_1_5_of_convergence h₀ hd hl hu hf.1
    (tendsto_partial_integrals h₀ hd hl hf) (tendsto_partial_integrals h₀ hd hl hg) heq

end
end LaplaceRevisited.AFTS
