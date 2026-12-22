import LaplaceAFTS.Convolution

/-! The first step kills the pole −1, while every step after activation multiplies by −2. -/
namespace LaplaceRevisited.AFTS.ConvolutionWitness
open Set Filter Finset
open scoped Topology
noncomputable section

def point : ℕ → ℝ
  | 0 => 0
  | n+1 => 1+3*n

private theorem increasing : StrictMono point := strictMono_nat_of_lt_succ fun n => by
  cases n <;> simp [point]

def scale : TimeScale where
  carrier := Set.range point
  nonempty' := ⟨_, ⟨0,rfl⟩⟩
  isClosed' := by
    apply isClosed_range_of_not_tendsto
    intro l φ hφ hlim
    have top : Tendsto point atTop atTop := tendsto_atTop_mono (fun n => by
      show (n:ℝ) ≤ point n
      cases n <;> simp [point]; linarith) tendsto_natCast_atTop_atTop
    exact ((top.comp hφ.tendsto_atTop).eventually_gt_atTop (l+1)).and
      (hlim.eventually_lt_const (by linarith : l < l+1)) |>.exists.elim
      fun _ h => (not_lt_of_ge h.1.le) h.2

theorem jump (n : ℕ) : scale.σ (point n) = point (n+1) := by
  have hn : point (n+1) ∈ scale := ⟨_,rfl⟩
  have h := increasing (Nat.lt_succ_self n)
  rw [scale.sigma_eq_sInf ⟨_,hn,h⟩]
  apply IsLeast.csInf_eq
  refine ⟨⟨hn,h⟩, ?_⟩
  rintro _ ⟨⟨m,rfl⟩,hm⟩
  exact increasing.monotone (increasing.lt_iff_lt.mp hm)

theorem nodes (n : ℕ) : node scale n = point n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [node,ih,jump]

private theorem grain (n : ℕ) : scale.μ (point n) = if n=0 then 1 else 3 := by
  rw [TimeScale.μ,jump]
  cases n <;> simp [point]; ring

private theorem lo (t : ℝ) (ht : t ∈ scale) : 1 ≤ scale.μ t := by
  obtain ⟨n,rfl⟩ := ht
  rw [grain]; split <;> norm_num

private theorem hi (t : ℝ) (ht : t ∈ scale) : scale.μ t ≤ 3 := by
  obtain ⟨n,rfl⟩ := ht
  rw [grain]; split <;> norm_num

private theorem origin : (0:ℝ) ∈ scale := ⟨0,rfl⟩

private theorem steps (n : ℕ) : step scale n = if n=0 then 1 else 3 := by
  simp only [step,nodes,grain]

def input := partialFractionInverse scale {()} (fun _ => -1) (fun _ => 1) (fun _ => 0)
def output := rationalConvolution scale input {()} (fun _ => -1) (fun _ => 1) (fun _ => 0)

theorem input_samples (n : ℕ) : input (node scale n) = if n=0 then 1 else 0 := by
  unfold input
  rw [partialFractionInverse_node _ _ _ _ _ origin (by norm_num : (0:ℝ)<1) lo]
  simp only [sum_singleton,one_mul,residue_zero_order]
  cases n with
  | zero => rfl
  | succ n =>
    simp only [Nat.succ_ne_zero, ite_false]
    induction n with
    | zero => norm_num [exponential,steps]
    | succ n ih => rw [exponential,ih,zero_mul]

theorem input_typeII : TypeIIData scale input 1 3 0 1 := by
  apply data_of_sample_bound origin zero_lt_one lo hi le_rfl zero_le_one
  intro n
  have h : growth (step scale) 0 n = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [growth,ih]
  rw [input_samples,h]; split <;> norm_num

theorem input_transform : TimeScale.Laplace.HasLaplace scale input (1/6) (6/7) := by
  have ext : 1+(1:ℝ)*0 < ‖1+(1:ℂ)*(1/6)‖ := by
    rw [show (1+(1:ℂ)*(1/6)) = ((7/6:ℝ):ℂ) by push_cast; ring]
    norm_num
  have dom : (1/6:ℂ) ∈ convergenceDomain scale input :=
    ⟨regressive_of_domain scale zero_lt_one lo le_rfl ext,
     (theorem_1_1 scale origin input zero_lt_one lo hi le_rfl zero_le_one ext input_typeII.growth_bound).1⟩
  convert hasLaplace_of_mem_convergenceDomain dom using 1
  rw [laplaceIntegral_eq_transform input_typeII ext, transform, tsum_eq_single 0]
  · norm_num [term, Function.comp_apply, input_samples, kernel, steps]
  · intro j hj; simp [term,Function.comp_apply,input_samples,hj]

theorem output_samples (n : ℕ) : output (node scale (n+1)) = (-2:ℂ)^n := by
  unfold output
  rw [rationalConvolution_node _ origin]
  unfold gridConvolution
  rw [Finset.sum_eq_single 0]
  · simp only [Function.comp_apply,input_samples,ite_true,steps,Complex.ofReal_one,
      one_mul]
    have h := congrFun (delayed_samples {()} (fun _ => (-1:ℂ)) (fun _ => 1) (fun _ => 0)
      origin zero_lt_one lo 1) (n+1)
    simp only [Function.comp_apply,insertDelay,Nat.le_add_left,ite_true,Nat.add_sub_cancel,
      sum_singleton,one_mul,residue_zero_order] at h
    refine h.trans ?_
    clear h
    induction n with
    | zero => simp [exponential]
    | succ n ih => rw [exponential,ih,pow_succ]; norm_num [shiftedGrid,steps]
  · intro j _ hj; simp [Function.comp_apply,input_samples,hj]
  · simp

private theorem kernel_tail (n : ℕ) :
    kernel (step scale) (1/6) (n+1) = (6/7:ℂ)*(2/3:ℂ)^n := by
  induction n with
  | zero => norm_num [kernel,steps]
  | succ n ih => rw [kernel,ih,pow_succ]; norm_num [steps]; ring

theorem transform_terms (n : ℕ) :
    term (step scale) (1/6) (output ∘ node scale) (n+1) = (12/7:ℂ)*(-4/3:ℂ)^n := by
  simp only [term, Function.comp_apply, steps, Nat.succ_ne_zero,ite_false,
    output_samples,kernel_tail,pow_succ]
  rw [show (-4/3:ℂ) = (-2)*(2/3) by norm_num,mul_pow]
  push_cast
  ring

/-- No finite value is the limit of the AFTS improper integrals at z = 1/6. -/
theorem diverges (L : ℂ) : ¬ TimeScale.Laplace.HasLaplace scale output (1/6) L := by
  intro h
  let I (n : ℕ) := ∑ j ∈ range n, term (step scale) (1/6) (output ∘ node scale) j
  have lim : Tendsto I atTop (𝓝 L) := by
    have hlim := samples_tendsto origin zero_lt_one lo h.2
    change Tendsto (fun n => scale.deltaIntegral (integrand scale (1/6) output) 0 (node scale n))
      atTop (𝓝 L) at hlim
    simpa only [I, partialSum_eq_deltaIntegral scale origin h.1] using hlim
  have delta := ((lim.comp (tendsto_add_atTop_nat 1)).sub lim)
  have hz : Tendsto (term (step scale) (1/6) (output ∘ node scale)) atTop (𝓝 0) := by
    simpa [Function.comp_def,I,Finset.sum_range_succ] using delta
  have small := ((hz.comp (tendsto_add_atTop_nat 1)).norm.eventually_lt_const
    (by norm_num : ‖(0:ℂ)‖ < 1)).exists
  obtain ⟨n,hn⟩ := small
  change ‖term _ _ _ (n+1)‖ < 1 at hn
  rw [transform_terms,norm_mul,norm_pow] at hn
  norm_num [norm_div] at hn
  nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4/3) (n := n)]

theorem outside_domain : (1/6:ℂ) ∉ convergenceDomain scale output :=
  fun h => diverges _ (hasLaplace_of_mem_convergenceDomain h)

/-- All poles of 1/(z(z+2)) are regressive on this scale. Its time-domain
partial fractions are (1 - e_{-2})/2. -/
def inversePair (t : ℝ) : ℂ := (1 - scale.deltaExp (fun _ => (-2 : ℂ)) t 0)/2

theorem minusTwo_regressive : scale.IsRegressive (fun _ => (-2 : ℂ)) := by
  refine ⟨scale.isRdContinuous_const _, ?_⟩
  rintro t ht
  obtain ⟨n,rfl⟩ := ht.1
  rw [Complex.real_smul, grain]
  split <;> norm_num

private theorem exp_pair_tail (n : ℕ) :
    scale.deltaExp (fun _ => (-2 : ℂ)) (point (n+1)) 0 = -((-5 : ℂ)^n) := by
  induction n with
  | zero =>
    rw [← jump, scale.deltaExp_sigma minusTwo_regressive (show point 0 ∈ scale from ⟨_, rfl⟩) origin, grain]
    norm_num [point]
  | succ n ih =>
    rw [← jump, scale.deltaExp_sigma minusTwo_regressive (show point (n+1) ∈ scale from ⟨_,rfl⟩) origin,
      grain, Complex.real_smul, ih, pow_succ]
    push_cast
    norm_num
    ring

private theorem pair_kernel (n : ℕ) :
    kernel (step scale) (4/3) (n+1) = (3/7 : ℂ) * (1/5 : ℂ)^n := by
  induction n with
  | zero => norm_num [kernel, steps]
  | succ n ih => rw [kernel, ih, pow_succ]; norm_num [steps]; ring

/-- The residue inverse diverges at the real frequency 4/3 > 1, even though
the rational transform has only regressive poles (0 and -2). -/
theorem inversePair_diverges (L : ℂ) : ¬ TimeScale.Laplace.HasLaplace scale inversePair (4/3) L := by
  intro h
  let I (n : ℕ) := ∑ j ∈ range n, term (step scale) (4/3) (inversePair ∘ node scale) j
  have lim : Tendsto I atTop (𝓝 L) := by
    have hl := samples_tendsto origin zero_lt_one lo h.2
    change Tendsto (fun n => scale.deltaIntegral (integrand scale (4/3) inversePair) 0 (node scale n)) atTop (𝓝 L) at hl
    simpa only [I, partialSum_eq_deltaIntegral scale origin h.1] using hl
  have hz : Tendsto (term (step scale) (4/3) (inversePair ∘ node scale)) atTop (𝓝 0) := by
    simpa [Function.comp_def, I, Finset.sum_range_succ] using
      ((lim.comp (tendsto_add_atTop_nat 1)).sub lim)
  have small := hz.norm.eventually_lt_const (by norm_num : ‖(0:ℂ)‖ < 9/70)
  obtain ⟨N,hN⟩ := eventually_atTop.1 small
  have hn := hN (2*N+1) (by omega)
  have evenpow : (-5:ℂ)^(2*N) = (5:ℂ)^(2*N) := by rw [pow_mul, pow_mul]; norm_num
  have term_eq : term (step scale) (4/3) (inversePair ∘ node scale) (2*N+1) =
      ((9/70 * ((1/5:ℝ)^(2*N)+1) : ℝ) : ℂ) := by
    simp only [term, Function.comp_apply, inversePair, nodes, exp_pair_tail, evenpow, pair_kernel,
      steps, Nat.succ_ne_zero, ite_false, sub_neg_eq_add, pow_succ]
    push_cast
    have prod : (5:ℂ)^(2*N)*(1/5:ℂ)^(2*N) = 1 := by rw [← mul_pow]; norm_num
    linear_combination (9/70 : ℂ) * prod
  rw [term_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hn
  linarith [show 0 ≤ (1/5:ℝ)^(2*N) by positivity]

end
end LaplaceRevisited.AFTS.ConvolutionWitness

