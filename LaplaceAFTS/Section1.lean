import LaplaceAFTS.IntegralTransform
import LaplaceAFTS.Uniqueness

/-! Supporting claims of Section 1: the Hilger circles, the region D, decay of the
exponential, the formula for F' in Theorem 1.2 and the measure in Section 1.3. -/

namespace LaplaceRevisited.AFTS
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

variable {T : TimeScale} {f : ℝ → ℂ} {d H c M h t : ℝ} {z w : ℂ}

/-- The Hilger circle H_t for graininess h = μ(t). -/
def hilgerCircle (h : ℝ) : Set ℂ := {z | 0 < ‖z+(h:ℂ)⁻¹‖ ∧ ‖z+(h:ℂ)⁻¹‖ < h⁻¹}

/-- The Hilger real part Re_μ(z) for positive graininess h = μ(t). -/
def hilgerRe (h : ℝ) (z : ℂ) : ℝ := (‖1+(h:ℂ)*z‖-1)/h

theorem hilgerRe_lt_iff (hh : 0 < h) (hc : 0 ≤ c) :
    hilgerRe h c < hilgerRe h z ↔ 1+h*c < ‖1+(h:ℂ)*z‖ := by
  have e : ‖1+(h:ℂ)*(c:ℂ)‖ = 1+h*c := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [hilgerRe, hilgerRe, div_lt_div_iff_of_pos_right hh, e, sub_lt_sub_iff_right]

/-- Re_μ*(z) > Re_μ*(c) implies Re_μ(z) > Re_μ(c) for every graininess μ ≥ μ*. -/
theorem hilgerRe_lt_of_le (hd : 0 < d) (hdh : d ≤ h) (hc : 0 ≤ c)
    (hz : hilgerRe d c < hilgerRe d z) : hilgerRe h c < hilgerRe h z := by
  have hh := hd.trans_le hdh
  rw [hilgerRe_lt_iff hd hc] at hz
  rw [hilgerRe_lt_iff hh hc]
  have pos : 0 < ‖1+(d:ℂ)*z‖ := lt_of_le_of_lt (by positivity) hz
  have sep := hilger_separation (μ := fun _ => h) hd (fun _ => hdh) hc hz 0
  have hq : (1+d*c)/‖1+(d:ℂ)*z‖ < 1 := (div_lt_one pos).mpr hz
  by_contra hn
  have h1 : 0 < 1+h*c := by positivity
  rcases (norm_nonneg (1+(h:ℂ)*z)).eq_or_lt with h0 | h0
  · simp only [← h0, mul_zero] at sep; linarith
  · nlinarith [mul_lt_mul_of_pos_right hq h0]

/-- The first two descriptions of D agree when μ attains its minimum. -/
theorem region_descriptions (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t) (hc : 0 ≤ c)
    (attained : ∃ t ∈ T, T.μ t = d) :
    (∀ t ∈ T, hilgerRe (T.μ t) c < hilgerRe (T.μ t) z) ↔ hilgerRe d c < hilgerRe d z := by
  refine ⟨fun hz => ?_, fun hz t ht => hilgerRe_lt_of_le hd (hl t ht) hc hz⟩
  obtain ⟨t, ht, e⟩ := attained
  exact e ▸ hz t ht

private theorem mem_circle_of_ratio (hh : 0 < h) (e : (h:ℂ)*w+1 ≠ 0)
    (lt : ‖(h:ℂ)*w+1‖ < 1) : w ∈ hilgerCircle h := by
  have hc : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have key : w+(h:ℂ)⁻¹ = ((h:ℂ)*w+1)*(h:ℂ)⁻¹ := by field_simp
  have pos : 0 < h⁻¹ := inv_pos.mpr hh
  rw [hilgerCircle, mem_ofPred_eq, key, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hh.le]
  exact ⟨mul_pos (norm_pos_iff.mpr e) pos, mul_lt_of_lt_one_left pos lt⟩

/-- If z ∈ D then ⊖z lies in H_t for every t. -/
theorem circleMinus_mem_hilgerCircle (hh : 0 < T.μ t) (hc : 0 ≤ c)
    (hz : hilgerRe (T.μ t) c < hilgerRe (T.μ t) z) :
    T.circleMinus (fun _ => z) t ∈ hilgerCircle (T.μ t) := by
  have lt := (hilgerRe_lt_iff hh hc).mp hz
  have big : 1 < ‖1+(T.μ t:ℂ)*z‖ := by nlinarith
  have ne : 1+(T.μ t:ℂ)*z ≠ 0 := norm_pos_iff.mp (by linarith)
  have e : (T.μ t:ℂ)*T.circleMinus (fun _ => z) t+1 = (1+(T.μ t:ℂ)*z)⁻¹ := by
    simp only [TimeScale.circleMinus, Complex.real_smul]; field_simp; ring
  refine mem_circle_of_ratio hh (e ▸ inv_ne_zero ne) ?_
  rw [e, norm_inv]; exact inv_lt_one_of_one_lt₀ big

/-- Lemma 1.1. -/
theorem lemma_1_1 (hh : 0 < T.μ t) (hc : 0 ≤ c)
    (hz : hilgerRe (T.μ t) c < hilgerRe (T.μ t) z) :
    T.circlePlus (T.circleMinus fun _ => z) (fun _ => (c:ℂ)) t ∈ hilgerCircle (T.μ t) := by
  have lt := (hilgerRe_lt_iff hh hc).mp hz
  have p : 0 < 1+T.μ t*c := by positivity
  have ne : 1+(T.μ t:ℂ)*z ≠ 0 := norm_pos_iff.mp (p.trans lt)
  have nc : 1+(T.μ t:ℂ)*c ≠ 0 := by exact_mod_cast p.ne'
  have e : (T.μ t:ℂ)*T.circlePlus (T.circleMinus fun _ => z) (fun _ => (c:ℂ)) t+1 =
      (1+(T.μ t:ℂ)*c)/(1+(T.μ t:ℂ)*z) := by
    simp only [TimeScale.circlePlus, TimeScale.circleMinus, Complex.real_smul]; field_simp; ring
  refine mem_circle_of_ratio hh (e ▸ div_ne_zero nc ne) ?_
  rw [e, norm_div, div_lt_one (p.trans lt)]
  convert lt using 1
  rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_of_nonneg p.le]

private theorem tendsto_of_samples (h₀ : (0:ℝ) ∈ T) (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t)
    {g : ℝ → ℂ} {L : ℂ} (hg : Tendsto (g ∘ node T) atTop (𝓝 L)) :
    Tendsto g (atTop ⊓ 𝓟 (T : Set ℝ)) (𝓝 L) := by
  intro U hU
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hg hU)
  have mono : Monotone (node T) := monotone_nat_of_le_succ fun n => T.le_sigma _
  have up : ∀ᶠ t in atTop ⊓ 𝓟 (T : Set ℝ), node T N < t :=
    (eventually_gt_atTop (node T N)).filter_mono inf_le_left
  have inT : ∀ᶠ t in atTop ⊓ 𝓟 (T : Set ℝ), t ∈ T := mem_inf_of_right (mem_principal_self _)
  change ∀ᶠ t in atTop ⊓ 𝓟 (T : Set ℝ), g t ∈ U
  filter_upwards [up, inT] with t ht htT
  obtain ⟨n, rfl⟩ := exists_node_eq h₀ hd hl htT ((mono (Nat.zero_le N)).trans ht.le)
  exact hN n (by by_contra hn; exact ht.not_ge (mono (not_le.mp hn).le))

/-- For regressive z in H_min, the circle of the largest graininess H, e_z(t,0) → 0. -/
theorem exponential_decay (h₀ : (0:ℝ) ∈ T) (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t)
    (hu : ∀ t ∈ T, T.μ t ≤ H) (reg : T.IsRegressive fun _ => z) (hz : z ∈ hilgerCircle H) :
    Tendsto (fun t => T.deltaExp (fun _ => z) t 0) (atTop ⊓ 𝓟 (T : Set ℝ)) (𝓝 0) := by
  have hH : 0 < H := hd.trans_le ((hl 0 h₀).trans (hu 0 h₀))
  have hHc : (H:ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  let q := ‖1+(H:ℂ)*z‖
  have hq : q < 1 := by
    have e : 1+(H:ℂ)*z = (H:ℂ)*(z+(H:ℂ)⁻¹) := by field_simp; ring
    change ‖1+(H:ℂ)*z‖ < 1
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hH.le]
    have := mul_lt_mul_of_pos_left hz.2 hH
    rwa [mul_inv_cancel₀ hH.ne'] at this
  let r := 1-d/H*(1-q)
  have dH : d/H ≤ 1 := (div_le_one hH).mpr ((hl 0 h₀).trans (hu 0 h₀))
  have hr0 : 0 ≤ r := by
    have := mul_le_mul dH (sub_le_self 1 (norm_nonneg _)) (sub_nonneg.mpr hq.le) zero_le_one
    simp only [r, q]; linarith
  have hr1 : r < 1 := by have := mul_pos (div_pos hd hH) (sub_pos.mpr hq); simp only [r]; linarith
  have factor (n : ℕ) : ‖1+(step T n:ℂ)*z‖ ≤ r := by
    have h1 := hl _ (node_mem T h₀ n)
    have h2 := hu _ (node_mem T h₀ n)
    let v := step T n/H
    have v0 : d/H ≤ v := div_le_div_of_nonneg_right h1 hH.le
    have v1 : v ≤ 1 := (div_le_one hH).mpr h2
    have vp : 0 ≤ v := (div_pos hd hH).le.trans v0
    have e : 1+(step T n:ℂ)*z = ((1-v:ℝ):ℂ)+(v:ℂ)*(1+(H:ℂ)*z) := by
      simp only [v]; push_cast; field_simp; ring
    calc _ ≤ (1-v)+v*q := by
          rw [e]
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg vp,
            Real.norm_of_nonneg (sub_nonneg.mpr v1)]
      _ ≤ r := by simp only [r]; nlinarith
  refine tendsto_of_samples h₀ hd hl (squeeze_zero_norm (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1))
  induction n with
  | zero => simp [node]
  | succ n ih =>
    have e := T.deltaExp_sigma reg (node_mem T h₀ n) h₀
    simp only [Function.comp_apply] at ih ⊢
    rw [node, e, Complex.real_smul, norm_mul, pow_succ, mul_comm]
    exact mul_le_mul ih (factor n) (norm_nonneg _) (pow_nonneg hr0 n)

/-- The remark after Theorem 1.1: e_{⊖z}(t,0) f(t) → 0 for z ∈ D. -/
theorem kernel_mul_tendsto_zero (hf : TypeIIData T f d H c M) (hz : 1+d*c < ‖1+(d:ℂ)*z‖) :
    Tendsto (fun t => T.deltaExp (T.circleMinus fun _ => z) t 0 * f t)
      (atTop ⊓ 𝓟 (T : Set ℝ)) (𝓝 0) := by
  have reg := regressive_of_domain T hf.d_pos hf.lower hf.c_nonneg hz
  have low (n : ℕ) : d ≤ step T n := hf.lower _ (node_mem T hf.zero_mem n)
  have sum := domain_convergence hf.d_pos low (fun n => hf.upper _ (node_mem T hf.zero_mem n))
    hf.c_nonneg hf.M_nonneg hz (sampled_growth hf)
  refine tendsto_of_samples hf.zero_mem hf.d_pos hf.lower (squeeze_zero_norm (fun n => ?_)
    (by simpa using sum.tendsto_atTop_zero.mul_const (d⁻¹+‖z‖)))
  have pos := hf.d_pos.trans_le (low n)
  have ne : 1+(step T n:ℂ)*z ≠ 0 := by
    simpa only [Complex.real_smul] using reg.one_add_mu_smul_ne_zero (node_mem T hf.zero_mem n)
  have hs : (step T n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have e : (kernel (step T) z n) * f (node T n) =
      term (step T) z (f ∘ node T) n * ((step T n:ℂ)⁻¹+z) := by
    simp only [term, kernel, Function.comp_apply]; field_simp
  simp only [Function.comp_apply]
  rw [← kernel_eq_deltaExp T hf.zero_mem reg, e, norm_mul]
  gcongr
  refine (norm_add_le _ _).trans ?_
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg pos.le]
  gcongr
  · exact hf.d_pos
  · exact low n

private theorem kernel_hasDerivAt (μ : ℕ → ℝ) (hr : ∀ n, 1+(μ n:ℂ)*z ≠ 0) (n : ℕ) :
    HasDerivAt (fun ζ => kernel μ ζ n)
      (-(∑ j ∈ Finset.range n, (μ j:ℂ)*(1/(1+(μ j:ℂ)*z)))*kernel μ z n) z := by
  induction n with
  | zero => simpa [kernel] using hasDerivAt_const z (1:ℂ)
  | succ n ih =>
    have hd : HasDerivAt (fun ζ : ℂ => 1+(μ n:ℂ)*ζ) (μ n:ℂ) z := by
      simpa using ((hasDerivAt_id z).const_mul (μ n:ℂ)).const_add 1
    refine (ih.div hd (hr n)).congr_deriv ?_
    have := hr n
    rw [Finset.sum_range_succ, kernel]
    generalize ∑ j ∈ Finset.range n, (μ j:ℂ)*(1/(1+(μ j:ℂ)*z)) = A
    field_simp
    ring

/-- The formula in the proof of Theorem 1.2: F'(z) = -L{g f}(z), where
g(t) = ∫₀^{σ(t)} 1/(1+μ(τ)z) Δτ. -/
theorem theorem_1_2_deriv (hf : TypeIIData T f d H c M) (hz : 1+d*c < ‖1+(d:ℂ)*z‖) :
    let g : ℝ → ℂ := fun t => T.deltaIntegral (fun u => 1/(1+(T.μ u:ℂ)*z)) 0 (T.σ t)
    z ∈ convergenceDomain T (fun t => g t * f t) ∧
      HasDerivAt (laplaceIntegral T f) (-laplaceIntegral T (fun t => g t * f t) z) z := by
  intro g
  let μ := step T
  have hd := hf.d_pos
  have hl (n : ℕ) : d ≤ μ n := hf.lower _ (node_mem T hf.zero_mem n)
  have hu (n : ℕ) : μ n ≤ H := hf.upper _ (node_mem T hf.zero_mem n)
  have reg := regressive_of_domain T hd hf.lower hf.c_nonneg hz
  have ne {ζ : ℂ} (hζ : 1+d*c < ‖1+(d:ℂ)*ζ‖) (n : ℕ) : 1+(μ n:ℂ)*ζ ≠ 0 := by
    simpa only [Complex.real_smul] using (regressive_of_domain T hd hf.lower hf.c_nonneg
      hζ).one_add_mu_smul_ne_zero (node_mem T hf.zero_mem n)
  obtain ⟨r, hr, hrz⟩ := exists_between hz
  let U := {ζ : ℂ | r < ‖1+(d:ℂ)*ζ‖}
  have op : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hrpos : 0 < r := lt_trans (by have := hf.c_nonneg; positivity : 0 < 1+d*c) hr
  let q := (1+d*c)/r
  have hq : 0 ≤ q := by have := hf.c_nonneg; positivity
  have hq1 : q < 1 := (div_lt_one hrpos).2 hr
  have sep (ζ : ℂ) (hζ : ζ ∈ U) (n : ℕ) : 1+μ n*c ≤ q*‖1+(μ n:ℂ)*ζ‖ := by
    refine (hilger_separation hd hl hf.c_nonneg (hr.trans hζ) n).trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
      (by have := hf.c_nonneg; positivity) hrpos (le_of_lt hζ)) (norm_nonneg _)
  have dt (ζ : ℂ) (hζ : 1+d*c < ‖1+(d:ℂ)*ζ‖) (n : ℕ) :=
    (kernel_hasDerivAt μ (ne hζ) (n+1)).const_mul ((μ n:ℂ)*(f ∘ node T) n)
  have sum := Complex.hasSum_deriv_of_summable_norm
    ((summable_geometric_of_lt_one hq hq1).mul_left (H*M))
    (F := fun n ζ => term μ ζ (f ∘ node T) n)
    (fun n ζ hζ => (dt ζ (hr.trans hζ) n).differentiableAt.differentiableWithinAt) op
    (fun n ζ hζ => term_norm_bound (fun k => hd.trans_le (hl k)) hu hf.c_nonneg hf.M_nonneg hq hq1
      (sep ζ hζ) (sampled_growth hf) n) (show z ∈ U from hrz)
  have each (n : ℕ) : deriv (fun ζ => term μ ζ (f ∘ node T) n) z =
      -term μ z ((fun t => g t * f t) ∘ node T) n := by
    refine (dt z hz n).deriv.trans ?_
    have e : g (node T n) = ∑ j ∈ Finset.range (n+1), (μ j:ℂ)*(1/(1+(μ j:ℂ)*z)) :=
      primitive_samples hf.zero_mem _ (n+1)
    simp only [term, Function.comp_apply, e]
    ring
  simp only [each] at sum
  have bridge := integral_of_summable_terms T hf.zero_mem (fun t => g t * f t) hd hf.lower reg
    (sum.summable.neg.congr fun n => neg_neg _).norm
  refine ⟨⟨reg, bridge.1⟩, ?_⟩
  have analytic := (theorem_1_2_analytic hf hz).differentiableAt.hasDerivAt
  convert analytic using 1
  have same : laplaceIntegral T f =ᶠ[𝓝 z] fun ζ => ∑' n, term μ ζ (f ∘ node T) n := by
    filter_upwards [op.mem_nhds hrz] with ζ hζ
    exact laplaceIntegral_eq_transform hf (hr.trans hζ)
  rw [same.deriv_eq, ← sum.tsum_eq, tsum_neg]
  exact congrArg Neg.neg bridge.2.1.symm

/-- Section 1.3, on any time scale. The Δ-measure of a measurable E ⊆ T is the
Lebesgue measure of its right-dense points plus the sum of μ(s) over its
right-scattered points. -/
theorem deltaMeasure_decomposition (T : TimeScale) {E : Set ℝ} (hE : MeasurableSet E)
    (hET : E ⊆ (T : Set ℝ)) :
    T.deltaMeasure E = volume (E ∩ {t | T.σ t = t}) +
      ∑' s : ↥(E ∩ T.rightScatteredSet), ENNReal.ofReal (T.μ s) := by
  have scat : T.rightScatteredSet.Countable := T.countable_rightScatteredSet
  have split : volume E = volume (E ∩ {t | T.σ t = t}) := by
    refine measure_congr ?_
    filter_upwards [(compl_mem_ae_iff.mpr (scat.measure_zero volume))] with t ht
    refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
    exact ((T.le_sigma t).eq_or_lt.resolve_right fun hlt => ht ⟨hET h, hlt⟩).symm
  rw [TimeScale.deltaMeasure, add_apply, Measure.restrict_apply hE,
    inter_eq_left.mpr hET, split, Measure.sum_apply _ hE]
  congr 1
  rw [tsum_subtype (E ∩ T.rightScatteredSet) fun s => ENNReal.ofReal (T.μ s),
    tsum_subtype T.rightScatteredSet
      fun s => (ENNReal.ofReal (T.μ s) • Measure.dirac s : Measure ℝ) E]
  refine tsum_congr fun s => ?_
  by_cases hs : s ∈ T.rightScatteredSet <;> by_cases he : s ∈ E <;>
    simp [indicator, hs, he, Measure.dirac_apply' _ hE]

/-- A measurable subset of T is Δ-null exactly when it has no right-scattered
point and its right-dense points have Lebesgue measure zero. -/
theorem deltaMeasure_eq_zero_iff (T : TimeScale) {E : Set ℝ} (hE : MeasurableSet E)
    (hET : E ⊆ (T : Set ℝ)) :
    T.deltaMeasure E = 0 ↔
      volume (E ∩ {t | T.σ t = t}) = 0 ∧ E ∩ T.rightScatteredSet = ∅ := by
  rw [deltaMeasure_decomposition T hE hET, add_eq_zero, tsum_eq_zero_iff]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h s => absurd s.2 (eq_empty_iff_forall_notMem.mp h _)⟩
  refine eq_empty_of_forall_notMem fun s hs => ?_
  have := h ⟨s, hs⟩
  rw [ENNReal.ofReal_eq_zero] at this
  exact this.not_gt (sub_pos.mpr hs.2.2)

end
end LaplaceRevisited.AFTS
