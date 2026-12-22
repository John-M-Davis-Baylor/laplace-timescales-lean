import LaplaceAFTS.Delay
import LaplaceRevisited.Delay

/-! Example 2.2. The primitive is the superposition of unit steps at σ(τ). -/
namespace LaplaceRevisited.AFTS
open Finset MeasureTheory
noncomputable section

theorem primitive_samples {T : TimeScale} (h₀ : (0 : ℝ) ∈ T) (f : ℝ → ℂ) (n : ℕ) :
    T.deltaIntegral f 0 (node T n) = ∑ j ∈ range n, (step T j : ℂ) * f (node T j) := by
  have hk (j : ℕ) : kernel (step T) 0 j = 1 := by
    induction j with
    | zero => rfl
    | succ j ih => simp [kernel, ih]
  have hzero : T.circleMinus (fun _ => (0 : ℂ)) = 0 := by
    funext u; simp [TimeScale.circleMinus]
  have he : integrand T 0 f = f := by
    funext u; simp only [integrand, hzero, T.deltaExp_zero, mul_one]
  simpa only [term, Function.comp_apply, hk, mul_one, he] using
    (partialSum_eq_deltaIntegral T h₀ (z := 0) T.isRegressive_zero f n).symm

private theorem zeroPole (μ : ℕ → ℝ) (n : ℕ) : residueSignal μ 0 0 n = 1 := by
  rw [residue_zero_order]
  induction n with
  | zero => rfl
  | succ n ih => simp [exponential, ih]

/-- The delta integral of the primitive converges absolutely throughout the
strict Hilger exterior determined by the input's own type II growth rate. -/
theorem example_2_2 {T : TimeScale} {f : ℝ → ℂ} {d B c M : ℝ} {z : ℂ}
    (hf : TypeIIData T f d B c M) (hz : 1+d*c < ‖1+(d:ℂ)*z‖) :
    z ∈ convergenceDomain T (T.deltaIntegral f 0) ∧
      laplaceIntegral T (T.deltaIntegral f 0) z = laplaceIntegral T f z / z := by
  let μ := step T
  let D (j : ℕ) := unitStepFrom (node T (j+1)) ∘ node T
  let A (p : ℕ × ℕ) := (μ p.1 : ℂ) * f (node T p.1) * term μ z (D p.1) p.2
  have hl (n : ℕ) : d ≤ μ n := hf.lower _ (node_mem T hf.zero_mem n)
  have hu (n : ℕ) : μ n ≤ B := hf.upper _ (node_mem T hf.zero_mem n)
  have mono : StrictMono (node T) := strictMono_nat_of_lt_succ fun j =>
    sub_pos.mp (hf.d_pos.trans_le (hl j))
  have stepValue (j n : ℕ) : D j n = if j+1 ≤ n then 1 else 0 := by
    simp [D,unitStepFrom,mono.le_iff_le]
  have hz₀ : 1 < ‖1+(d:ℂ)*z‖ := lt_of_le_of_lt (by linarith [mul_nonneg hf.d_pos.le hf.c_nonneg]) hz
  have reg := regressive_of_domain T hf.d_pos hf.lower hf.c_nonneg hz
  have sf := domain_convergence hf.d_pos hl hu hf.c_nonneg hf.M_nonneg hz (sampled_growth hf)
  have hs : Summable A := by
    have hg (ν : ℕ → ℝ) (n : ℕ) : growth ν 0 n = 1 := by
      induction n with
      | zero => rfl
      | succ n ih => simp [growth, ih]
    have h := pole_convolution_absolute_of_bound (μ := μ) (a := 0) 0 (f ∘ node T)
      hf.d_pos hl hu (le_refl 0) (fun s n => by simp [zeroPole,hg]) (by simpa using hz₀) sf
    apply h.of_norm.congr
    intro p
    simp only [A, term, Function.comp_apply, poleColumn, insertDelay, zeroPole, stepValue]
  have row (n : ℕ) : (∑' j, A (j,n)) = term μ z (T.deltaIntegral f 0 ∘ node T) n := by
    rw [tsum_eq_sum (s := range n) (fun j hj => by
      have hn : ¬j+1 ≤ n := by simpa using hj
      simp only [A,term,stepValue,ite_eq_right hn,mul_zero,zero_mul])]
    simp only [A,term, Function.comp_apply, primitive_samples hf.zero_mem, mul_sum, sum_mul]
    apply sum_congr rfl
    intro j hj
    rw [stepValue, ite_eq_left (Nat.succ_le_of_lt (mem_range.mp hj))]
    dsimp only [μ]; ring
  have col (j : ℕ) : (∑' n, A (j,n)) = term μ z (f ∘ node T) j / z := by
    have delay := (definition_2_1_unit_step hf.zero_mem hf.d_pos hf.lower hf.upper
      (node_mem T hf.zero_mem j) (mono.monotone (Nat.zero_le j)) hz₀).2
    have data := unitStep_typeII hf.zero_mem hf.d_pos hf.lower hf.upper (node T (j+1))
    have value : transform μ z (D j) = kernel μ z (j+1) / z := by
      rw [kernel_eq_deltaExp T hf.zero_mem reg]
      exact (laplaceIntegral_eq_transform data (by simpa using hz₀)).symm.trans delay
    simp only [A,tsum_mul_left]
    change _ * transform μ z (D j) = _
    rw [value]; simp only [term, Function.comp_apply]; ring
  have sr := hs.prod_symm.hasSum.prod_fiberwise (fun n => (hs.prod_symm.prod_factor n).hasSum)
  have sc : Summable (term μ z (T.deltaIntegral f 0 ∘ node T)) := sr.summable.congr row
  have bridge := integral_of_summable_terms T hf.zero_mem _ hf.d_pos hf.lower reg sc.norm
  refine ⟨⟨reg, bridge.1⟩, ?_⟩
  rw [laplaceIntegral_eq_transform hf hz]
  change (∫ t in Set.Ici 0, integrand T z (T.deltaIntegral f 0) t ∂T.deltaMeasure) = _
  rw [← bridge.2.1]
  calc
    _ = ∑' n, ∑' j, A (j,n) := tsum_congr fun n => (row n).symm
    _ = ∑' j, ∑' n, A (j,n) := Summable.tsum_comm (f := fun j n => A (j,n)) hs
    _ = ∑' j, term μ z (f ∘ node T) j / z := tsum_congr col
    _ = _ := by simp only [div_eq_mul_inv,tsum_mul_right,transform,μ]

theorem hasLaplace_primitive {T : TimeScale} {f : ℝ → ℂ} {d B c M : ℝ} {z : ℂ}
    (hf : TypeIIData T f d B c M) (hz : 1+d*c < ‖1+(d:ℂ)*z‖) :
    TimeScale.Laplace.HasLaplace T (T.deltaIntegral f 0) z (laplaceIntegral T f z / z) := by
  obtain ⟨dom, value⟩ := example_2_2 hf hz
  rw [← value]
  exact hasLaplace_of_mem_convergenceDomain dom

end
end LaplaceRevisited.AFTS

