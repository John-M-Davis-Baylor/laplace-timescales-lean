import LaplaceAFTS.FunctionalUniqueness

/-! A concrete test space for Figure 4: arbitrary complex values on the
unilateral nodes, with the product (pointwise convergence) topology. -/
namespace LaplaceRevisited.AFTS.FigureFour
open Set Filter
open scoped Topology
noncomputable section

abbrev NodeTest := ℕ → ℂ

def sampledKernel (T : TimeScale) (x : ℝ) : NodeTest :=
  fun n => kernelTest T (x : ℂ) (node T n)

private def spike (i : ℕ) : NodeTest := fun n => if i = n then 1 else 0

private def shift : NodeTest →L[ℂ] NodeTest :=
  ContinuousLinearMap.pi (fun n => match n with
    | 0 => 0
    | k+1 => ContinuousLinearMap.proj (R := ℂ) k)

private theorem shift_spike (i : ℕ) : shift (spike i) = spike (i+1) := by
  funext n
  cases n <;> simp [shift, spike]

private theorem inverse_factor_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => (1 + (a : ℂ) * (x : ℂ))⁻¹) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_left atTop (1 : ℝ) (tendsto_id.const_mul_atTop ha))
  simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp h

private theorem kernel_limit (μ : ℕ → ℝ) (hp : ∀ i, 0 < μ i) :
    Tendsto (fun x : ℝ => kernel μ (x : ℂ)) atTop (𝓝 (spike 0)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  induction i with
  | zero => simp [kernel, spike]
  | succ i ih =>
    simpa [kernel, div_eq_mul_inv, spike] using ih.mul (inverse_factor_limit (hp i))

/-- Every closed subspace containing the large-frequency kernels contains
each coordinate impulse. Dropping the first step uses its own graininess. -/
private theorem spike_mem (n : ℕ) (μ : ℕ → ℝ) (hp : ∀ i, 0 < μ i)
    (S : Submodule ℂ NodeTest) (closed : IsClosed (S : Set NodeTest))
    (hK : ∀ᶠ x : ℝ in atTop, kernel μ (x : ℂ) ∈ S) : spike n ∈ S := by
  induction n generalizing μ S with
  | zero => exact closed.mem_of_tendsto (kernel_limit μ hp) hK
  | succ n ih =>
    have h0 := closed.mem_of_tendsto (kernel_limit μ hp) hK
    let V := S.comap shift.toLinearMap
    have hV : IsClosed (V : Set NodeTest) := closed.preimage shift.continuous
    have ht : ∀ᶠ x : ℝ in atTop, kernel (fun k => μ (k+1)) (x : ℂ) ∈ V := by
      filter_upwards [hK, eventually_gt_atTop (0 : ℝ)] with x hx hpos
      change shift (kernel _ _) ∈ S
      have hn : 1 + (μ 0 : ℂ) * (x : ℂ) ≠ 0 := by
        exact_mod_cast (add_pos zero_lt_one (mul_pos (hp 0) hpos)).ne'
      have eqn : shift (kernel (fun k => μ (k+1)) (x : ℂ)) =
          (1 + (μ 0 : ℂ) * (x : ℂ)) • (kernel μ (x : ℂ) - spike 0) := by
        funext j
        cases j with
        | zero => simp [shift, kernel, spike]
        | succ j =>
          change _ = _ * (kernel μ _ (j+1) - _)
          rw [kernel_tail]
          simp [shift, spike, hn]
      rw [eqn]
      exact S.smul_mem _ (S.sub_mem hx h0)
    have hs : shift (spike n) ∈ S := ih _ (fun k => hp (k+1)) V hV ht
    rwa [shift_spike] at hs

/-- Every positive real frequency is regressive on an AFTS time scale. -/
private theorem positive_regressive (T : TimeScale) {x : ℝ} (hx : 0 < x) :
    T.IsRegressive (fun _ => (x : ℂ)) := by
  apply T.isRegressive_ofReal
  refine ⟨T.isRdContinuous_const _, fun t _ => ?_⟩
  change 1 + T.μ t * x ≠ 0
  exact (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (T.mu_nonneg t) hx.le)).ne'

/-- An arbitrary real frequency cutoff is allowed. With a positive lower
graininess bound the nodes enumerate the whole nonnegative scale (exists_node_eq). -/
theorem sampledKernel_dense (T : TimeScale) (h₀ : (0 : ℝ) ∈ T)
    (hp : ∀ n, 0 < step T n) (R : ℝ) :
    Dense (Submodule.span ℂ (sampledKernel T '' Ioi R) : Set NodeTest) := by
  let S := Submodule.span ℂ (sampledKernel T '' Ioi R)
  have hK : ∀ᶠ x : ℝ in atTop, kernel (step T) (x : ℂ) ∈ S.topologicalClosure := by
    filter_upwards [eventually_gt_atTop R, eventually_gt_atTop (0 : ℝ)] with x hx hpos
    have eqn : kernel (step T) (x : ℂ) = sampledKernel T x :=
      funext (kernel_eq_deltaExp T h₀ (positive_regressive T hpos))
    rw [eqn]
    exact S.le_topologicalClosure (Submodule.subset_span ⟨x, hx, rfl⟩)
  have spikes := fun n => spike_mem n (step T) hp _ S.isClosed_topologicalClosure hK
  intro f
  let trunc (N : ℕ) : NodeTest := ∑ i ∈ Finset.range N, f i • spike i
  have ht : Tendsto trunc atTop (𝓝 f) := by
    apply tendsto_pi_nhds.mpr
    intro k
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop k] with N hN
    simp [trunc, Finset.sum_apply, spike, Finset.mem_range.mpr hN]
  exact S.isClosed_topologicalClosure.mem_of_tendsto ht (.of_forall fun N =>
    S.topologicalClosure.sum_mem fun i _ => S.topologicalClosure.smul_mem _ (spikes i))

/-- Transform one on a positive real tail uniquely determines origin
evaluation among all continuous linear functionals on the product test space. -/
theorem sampledKernel_unique (T : TimeScale) (h₀ : (0 : ℝ) ∈ T)
    (hp : ∀ n, 0 < step T n) (L : NodeTest →L[ℂ] ℂ)
    (hL : ∀ᶠ x : ℝ in atTop, L (sampledKernel T x) = 1) :
    L = ContinuousLinearMap.proj (R := ℂ) 0 := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 hL
  apply ContinuousLinearMap.ext_on (sampledKernel_dense T h₀ hp R)
  rintro _ ⟨x, hx, rfl⟩
  exact (hR x hx.le).trans (T.deltaExp_self _ _).symm

/-- In the pointwise topology a continuous linear functional depends on a
finite prefix. Otherwise normalized tests vanishing on longer prefixes would
converge pointwise to zero while their images remained one. -/
theorem continuous_depends_on_prefix (L : NodeTest →L[ℂ] ℂ) :
    ∃ N : ℕ, ∀ f g : NodeTest, (∀ i < N, f i = g i) → L f = L g := by
  suffices h : ∃ N : ℕ, ∀ f : NodeTest, (∀ i < N, f i = 0) → L f = 0 by
    obtain ⟨N, hN⟩ := h
    refine ⟨N, fun f g hagree => sub_eq_zero.mp ?_⟩
    rw [← map_sub]
    exact hN _ fun i hi => sub_eq_zero.mpr (hagree i hi)
  by_contra h
  push Not at h
  choose f hf hn using h
  let u (N : ℕ) : NodeTest := (L (f N))⁻¹ • f N
  have lim : Tendsto u atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with N hN
    simp [u, hf N i hN]
  have images (N : ℕ) : L (u N) = 1 := by simp [u, hn N]
  have hz : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, images] using L.continuous.continuousAt.tendsto.comp lim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hz)

abbrev ForwardPoint (T : TimeScale) := ↥((T : Set ℝ) ∩ Ici (0 : ℝ))
abbrev ScaleTest (T : TimeScale) := ForwardPoint T → ℂ

def scaleKernel (T : TimeScale) (x : ℝ) : ScaleTest T :=
  fun t => kernelTest T (x : ℂ) t

/-- Transfer density from node indices to all nonnegative time-scale points.
The uniform lower bound ensures that the forward orbit exhausts this set. -/
theorem scaleKernel_dense (T : TimeScale) (h₀ : (0 : ℝ) ∈ T) {d : ℝ} (hd : 0 < d)
    (hl : ∀ t ∈ T, d ≤ T.μ t) (R : ℝ) :
    Dense (Submodule.span ℂ (scaleKernel T '' Ioi R) : Set (ScaleTest T)) := by
  have hp (n : ℕ) : 0 < step T n := hd.trans_le (hl _ (node_mem T h₀ n))
  have inc : StrictMono (node T) := strictMono_nat_of_lt_succ fun n => sub_pos.mp (hp n)
  let pt (n : ℕ) : ForwardPoint T := ⟨node T n, node_mem T h₀ n, inc.monotone (Nat.zero_le n)⟩
  let e : ℕ ≃ ForwardPoint T := Equiv.ofBijective pt
    ⟨fun _ _ h => inc.injective (congrArg Subtype.val h), fun t => by
      obtain ⟨n, hn⟩ := exists_node_eq h₀ hd hl t.property.1 t.property.2
      exact ⟨n, Subtype.ext hn⟩⟩
  let lift : NodeTest →L[ℂ] ScaleTest T :=
    ContinuousLinearMap.pi fun t => ContinuousLinearMap.proj (R := ℂ) (e.symm t)
  have onto : Function.Surjective lift := fun g => ⟨fun n => g (e n),
    funext fun t => congrArg g (e.apply_symm_apply t)⟩
  have agree (x : ℝ) : lift (sampledKernel T x) = scaleKernel T x := by
    funext t
    change kernelTest T (x : ℂ) (node T (e.symm t)) = kernelTest T (x : ℂ) t.val
    have hpt : (e (e.symm t)).val = t.val := congrArg Subtype.val (e.apply_symm_apply t)
    change node T (e.symm t) = t.val at hpt
    rw [hpt]
  have h : Dense (lift '' (Submodule.span ℂ (sampledKernel T '' Ioi R) : Set NodeTest)) :=
    onto.denseRange.dense_image lift.continuous (sampledKernel_dense T h₀ hp R)
  apply Dense.mono _ h
  rintro _ ⟨v, hv, rfl⟩
  have sub : Submodule.span ℂ (sampledKernel T '' Ioi R) ≤
      (Submodule.span ℂ (scaleKernel T '' Ioi R)).comap lift.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    change lift (sampledKernel T x) ∈ Submodule.span ℂ (scaleKernel T '' Ioi R)
    rw [agree]
    exact Submodule.subset_span ⟨x, hx, rfl⟩
  exact sub hv

theorem scaleKernel_unique (T : TimeScale) (h₀ : (0 : ℝ) ∈ T) {d : ℝ} (hd : 0 < d)
    (hl : ∀ t ∈ T, d ≤ T.μ t) (L : ScaleTest T →L[ℂ] ℂ)
    (hL : ∀ᶠ x : ℝ in atTop, L (scaleKernel T x) = 1) :
    L = ContinuousLinearMap.proj (R := ℂ) (⟨0, h₀, show (0 : ℝ) ≤ 0 from le_rfl⟩ : ForwardPoint T) := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 hL
  apply ContinuousLinearMap.ext_on (scaleKernel_dense T h₀ hd hl R)
  rintro _ ⟨x, hx, rfl⟩
  exact (hR x hx.le).trans (T.deltaExp_self _ _).symm

end
end LaplaceRevisited.AFTS.FigureFour
