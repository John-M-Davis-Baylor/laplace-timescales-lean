import LaplaceRevisited.Core
namespace LaplaceRevisited
noncomputable section
open Filter Finset
open scoped Topology

def realKernel (μ : ℕ → ℝ) (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => realKernel μ s n / (1+μ n*s)

def mass (μ : ℕ → ℝ) (s : ℝ) (n : ℕ) := (s*μ n)*realKernel μ s (n+1)

theorem real_kernel_cast (μ : ℕ → ℝ) (s : ℝ) (n : ℕ) :
    (realKernel μ s n : ℂ) = kernel μ s n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [kernel,realKernel,ih]

theorem mass_term (μ : ℕ → ℝ) (s : ℝ) (f : ℕ → ℂ) (n : ℕ) :
    (mass μ s n:ℂ)*f n = (s:ℂ)*term μ s f n := by
  simp [mass,term,real_kernel_cast]
  ring

theorem mass_probability {μ : ℕ → ℝ} {d s : ℝ} (hd : 0 < d) (hl : ∀ n, d ≤ μ n)
    (hs : 0 < s) : (∀ n, 0 ≤ mass μ s n) ∧ HasSum (mass μ s) 1 := by
  have pos (n : ℕ) : 0 < realKernel μ s n := by
    induction n with
    | zero => exact zero_lt_one
    | succ n ih => exact div_pos ih (by have := hd.trans_le (hl n); positivity)
  have hm (n : ℕ) : 0 ≤ mass μ s n := by
    dsimp [mass]; exact mul_nonneg (mul_nonneg hs.le (hd.trans_le (hl n)).le) (pos _).le
  have bound (n : ℕ) : realKernel μ s n ≤ ((1+d*s)⁻¹)^n := by
    induction n with
    | zero => simp [realKernel]
    | succ n ih =>
      rw [realKernel,div_eq_mul_inv,pow_succ]
      apply mul_le_mul ih _ (by have := hd.trans_le (hl n); positivity) (by positivity)
      apply inv_anti₀ (by positivity)
      gcongr
      exact hl n
  have lim := squeeze_zero (fun n => (pos n).le) bound
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by
      rw [inv_lt_one₀ (by positivity)]; nlinarith [mul_pos hd hs]))
  have partialSums (n : ℕ) : ∑ j ∈ range n, mass μ s j = 1-realKernel μ s n := by
    induction n with
    | zero => simp [realKernel]
    | succ n ih =>
      rw [sum_range_succ,ih]
      simp only [mass,realKernel]
      have hh : 1+μ n*s ≠ 0 := by have := hd.trans_le (hl n); positivity
      have cancel := div_mul_cancel₀ (realKernel μ s n) hh
      linear_combination cancel
  refine ⟨hm,(hasSum_iff_tendsto_nat_of_nonneg hm 1).2 ?_⟩
  simp_rw [partialSums]
  simpa using lim.const_sub 1

theorem mass_vanishes (μ : ℕ → ℝ) (n : ℕ) :
    Tendsto (fun s => mass μ s n) (𝓝 0) (𝓝 0) := by
  have cont (k : ℕ) : ContinuousAt (fun s => realKernel μ s k) 0 := by
    induction k with
    | zero => exact continuousAt_const
    | succ k ih =>
      simp only [realKernel]
      exact ih.div (by fun_prop) (by simp)
  have hh : ContinuousAt (fun s => mass μ s n) 0 :=
    (continuousAt_id.mul continuousAt_const).mul (cont (n+1))
  simpa [mass] using hh.tendsto

/-- The real-axis Abelian final-value theorem on every grid with a positive
lower graininess bound. No summability of the derivative is required. -/
theorem final_value {μ : ℕ → ℝ} {d : ℝ} {f : ℕ → ℂ} {L : ℂ}
    (hd : 0 < d) (hl : ∀ n, d ≤ μ n) (hf : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun s : ℝ => (s:ℂ)*transform μ s f) (𝓝[>] 0) (𝓝 L) := by
  have herr := hf.sub_const L
  obtain ⟨B,hB⟩ := herr.norm.bddAbove_range
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hf) (ε/2) (by positivity))
  have pre (k : ℕ) : Tendsto (fun s => ∑ i ∈ range k, mass μ s i * ‖f i-L‖) (𝓝 0) (𝓝 0) := by
    induction k with
    | zero => simp
    | succ k ih => simpa [sum_range_succ] using ih.add ((mass_vanishes μ k).mul_const ‖f k-L‖)
  filter_upwards [((pre N).eventually_lt_const (by positivity : 0 < ε/2)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with s hpre hs
  obtain ⟨hm,hsum⟩ := mass_probability hd hl (show 0 < s from hs)
  let b (i : ℕ) := mass μ s i * ‖f i-L‖
  have sb : Summable b := Summable.of_nonneg_of_le (fun i => mul_nonneg (hm i) (norm_nonneg _))
    (fun i => mul_le_mul_of_nonneg_left (hB ⟨i,rfl⟩) (hm i)) (hsum.summable.mul_right B)
  have en (i : ℕ) : ‖(mass μ s i:ℂ)*(f i-L)‖ = b i := by
    simp [b,Real.norm_eq_abs,abs_of_nonneg (hm i)]
  have se : Summable fun i => ‖(mass μ s i:ℂ)*(f i-L)‖ := by simpa only [en] using sb
  have constSum : HasSum (fun i => (mass μ s i:ℂ)*L) L := by
    simpa using (Complex.hasSum_ofReal.mpr hsum).mul_right L
  have diff : (s:ℂ)*transform μ s f - L = ∑' i, (mass μ s i:ℂ)*(f i-L) := by
    have add := se.of_norm.hasSum.add constSum
    simp only [← mul_add, sub_add_cancel, mass_term] at add
    have hv := add.tsum_eq
    rw [tsum_mul_left] at hv
    unfold transform
    linear_combination hv
  rw [dist_eq_norm,diff]
  apply lt_of_le_of_lt (norm_tsum_le_tsum_norm se)
  simp only [en]
  rw [← sb.sum_add_tsum_nat_add N]
  have tail : (∑' i, b (i+N)) ≤ ε/2 := by
    have st := (summable_nat_add_iff N).2 hsum.summable
    have le := ((summable_nat_add_iff N).2 sb).tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left
      (show ‖f (i+N)-L‖ ≤ ε/2 by simpa only [dist_eq_norm] using (hN (i+N) (by omega)).le)
      (hm _)) (st.mul_right (ε/2))
    have total := hsum.summable.sum_add_tsum_nat_add N
    rw [hsum.tsum_eq] at total
    rw [tsum_mul_right] at le
    have nonneg := sum_nonneg (s := range N) (fun i _ => hm i)
    exact le.trans (by nlinarith [mul_nonneg nonneg (by positivity : 0 ≤ ε/2)])
  dsimp [b] at *
  linarith

end
end LaplaceRevisited
