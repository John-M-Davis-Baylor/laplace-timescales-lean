import LaplaceRevisited.Core
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

namespace LaplaceRevisited
noncomputable section
open Filter MeasureTheory
open scoped Topology

def witness (z : ℂ) := 1/(z*(z+1))

/-- The rational witness is holomorphic on the unit-grid domain with c=1. -/
theorem witness_differentiable {z : ℂ} (h : 2 < ‖1+z‖) :
    DifferentiableAt ℂ witness z := by
  have h0 : z ≠ 0 := by rintro rfl; norm_num at h
  have h1 : z+1 ≠ 0 := by intro he; rw [add_comm,he] at h; norm_num at h
  unfold witness
  fun_prop (disch := exact mul_ne_zero h0 h1)

/-- Uniform decay at infinity in the reciprocal coordinate. -/
theorem witness_decay : Tendsto (fun w : ℂ => witness w⁻¹) (𝓝[≠] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun w : ℂ => w^2/(1+w)) 0 := by fun_prop (disch := norm_num)
  have lim : Tendsto (fun w : ℂ => w^2/(1+w)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hn : w ≠ (0:ℂ) := hw
  unfold witness
  rw [show w⁻¹+1 = (1+w)/w by field_simp]
  simp [div_eq_mul_inv,pow_two,mul_assoc,mul_comm,mul_left_comm]

private theorem witness_majorant_integrable : Integrable (fun t : ℝ => (1+t^2)⁻¹) := by
  have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℝ)) (r := 2) (by simp)
  convert h using 1
  ext t
  norm_num [Real.norm_eq_abs,sq_abs]
  rw [Real.rpow_neg_one]

/-- Absolute Bromwich-line integrability for the rational shadow, c=1. -/
theorem witness_line_integrable :
    Integrable (fun t : ℝ => witness (1+(t:ℂ)*Complex.I)) := by
  let line (t : ℝ) : ℂ := 1 + (t : ℂ) * Complex.I
  have hc : Continuous line := by dsimp [line]; fun_prop
  have hd := hc.mul (hc.add (continuous_const (y := (1 : ℂ))))
  have hn (t : ℝ) : line t * (line t + 1) ≠ 0 := by
    apply mul_ne_zero <;> intro h <;> have e := congrArg Complex.re h <;>
      norm_num [line, Complex.mul_re] at e
  have cont : Continuous (fun t : ℝ => witness (1+(t:ℂ)*Complex.I)) := by
    exact (continuous_const (y := (1 : ℂ))).div hd hn
  apply witness_majorant_integrable.mono' cont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  let z := (1:ℂ)+(t:ℂ)*Complex.I
  have h0 : ‖z‖^2 = 1+t^2 := by simp [z,Complex.sq_norm,Complex.normSq_apply]; ring
  have h1 : ‖z+1‖^2 = 4+t^2 := by simp [z,Complex.sq_norm,Complex.normSq_apply]; ring
  have pos : 0 < ‖z‖ := by nlinarith [norm_nonneg z,sq_nonneg t]
  have cmp : ‖z‖ ≤ ‖z+1‖ := by nlinarith [norm_nonneg (z+1),norm_nonneg z]
  change ‖1/(z*(z+1))‖ ≤ _
  rw [one_div,norm_inv,norm_mul]
  apply inv_anti₀ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left cmp pos.le]

end
end LaplaceRevisited
