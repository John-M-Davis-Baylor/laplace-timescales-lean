import LaplaceRevisited.FinalValue
namespace LaplaceRevisited
noncomputable section
open Filter
open scoped Topology

/-- Steps approach 1 from above. At z=-3 the strict gap is lost at the
limiting graininess, although it holds at each individual step. -/
def boundarySteps (n : ℕ) : ℝ := 1+2/(2*((n:ℝ)+2)^2-3)

theorem boundary_steps_bounds (n : ℕ) : 1 < boundarySteps n ∧ boundarySteps n ≤ 2 := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have den : 2*((n:ℝ)+2)^2-3 ≥ 5 := by nlinarith [sq_nonneg (n:ℝ)]
  constructor
  · unfold boundarySteps
    linarith [div_pos (by norm_num : (0:ℝ)<2) (show 0 < 2*((n:ℝ)+2)^2-3 by linarith)]
  · unfold boundarySteps
    have h : 2/(2*((n:ℝ)+2)^2-3) ≤ 1 := by
      apply (div_le_one (by linarith)).2
      linarith
    linarith

theorem pointwise_gap (n : ℕ) :
    1+boundarySteps n < ‖1+(boundarySteps n:ℂ)*(-3)‖ := by
  have hs := (boundary_steps_bounds n).1
  rw [show 1+(boundarySteps n:ℂ)*(-3) = ((1-3*boundarySteps n:ℝ):ℂ) by push_cast; ring,
    Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith)]
  linarith

theorem boundary_product (n : ℕ) :
    growth boundarySteps 1 n * |realKernel boundarySteps (-3) n| =
      ((n:ℝ)+2)/(2*((n:ℝ)+1)) := by
  induction n with
  | zero => norm_num [growth,realKernel]
  | succ n ih =>
    have hs := (boundary_steps_bounds n).1
    simp only [growth, realKernel, abs_div, mul_one, Nat.cast_succ]
    rw [abs_of_neg (by linarith : 1+boundarySteps n*(-3)<0)]
    calc
      _ = (growth boundarySteps 1 n * |realKernel boundarySteps (-3) n|) *
          ((1+boundarySteps n)/(-(1+boundarySteps n*(-3)))) := by ring
      _ = _ := by
        rw [ih]
        have hn := Nat.cast_nonneg (α := ℝ) n
        have den : 0 < 2*((n:ℝ)+2)^2-3 := by nlinarith [sq_nonneg (n:ℝ)]
        have hh : -(1+boundarySteps n*(-3)) ≠ 0 := by linarith
        have ratio : (1+boundarySteps n)/(-(1+boundarySteps n*(-3))) =
              (((n:ℝ)+1)*(n+3))/(n+2)^2 := by
          apply (div_eq_div_iff hh (by positivity)).2
          unfold boundarySteps
          field_simp [den.ne']
          ring
        rw [ratio]
        field_simp
        ring

theorem pointwise_absolute_diverges :
    ¬ Summable (fun n => ‖term boundarySteps (-3) (fun j => (growth boundarySteps 1 j:ℂ)) n‖) := by
  intro h
  have limit := h.tendsto_atTop_zero
  have ev := limit.eventually_lt_const (by norm_num : (0:ℝ)<1/6)
  obtain ⟨n,hn⟩ := ev.exists
  have hs := (boundary_steps_bounds n).1
  have pos := growth_nonneg (fun k => (zero_lt_one.trans (boundary_steps_bounds k).1).le)
    (show (0:ℝ) ≤ 1 by norm_num) n
  have castK : kernel boundarySteps (-3) (n+1) = ((realKernel boundarySteps (-3) (n+1):ℝ):ℂ) := by
    simpa using (real_kernel_cast boundarySteps (-3) (n+1)).symm
  simp only [term,castK,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pos,
    abs_of_pos (zero_lt_one.trans hs),realKernel,abs_div,
    abs_of_neg (by linarith : 1+boundarySteps n*(-3)<0)] at hn
  have lower : (1/2:ℝ) ≤ growth boundarySteps 1 n * |realKernel boundarySteps (-3) n| := by
    rw [boundary_product,le_div_iff₀ (by positivity)]
    linarith
  rw [← mul_div_assoc, div_lt_iff₀ (by linarith)] at hn
  nlinarith [mul_le_mul_of_nonneg_left lower (zero_lt_one.trans hs).le]

end
end LaplaceRevisited
