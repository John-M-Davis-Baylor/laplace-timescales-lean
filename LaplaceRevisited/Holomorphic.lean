import LaplaceRevisited.Core
import Mathlib.Analysis.Complex.LocallyUniformLimit

namespace LaplaceRevisited
noncomputable section
open Filter
open scoped Topology

/-- Strictly inside the exterior Hilger domain the geometric majorant is
uniform over a neighborhood of each spectral parameter. -/
theorem transform_analytic {μ : ℕ → ℝ} {d H c M : ℝ} {z : ℂ} {f : ℕ → ℂ}
    (hd : 0 < d) (hl : ∀ n, d ≤ μ n) (hu : ∀ n, μ n ≤ H)
    (hc : 0 ≤ c) (hM : 0 ≤ M) (hz : 1+d*c < ‖1+(d:ℂ)*z‖)
    (hf : ∀ n, ‖f n‖ ≤ M * growth μ c n) :
    AnalyticAt ℂ (fun w => transform μ w f) z := by
  obtain ⟨r,hr,hrz⟩ := exists_between hz
  let U := {w : ℂ | r < ‖1+(d:ℂ)*w‖}
  have op : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hrpos : 0 < r := lt_trans (by positivity : 0 < 1+d*c) hr
  let q := (1+d*c)/r
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := (div_lt_one hrpos).2 hr
  have sep (w : ℂ) (hw : w ∈ U) (n : ℕ) : 1+μ n*c ≤ q*‖1+(μ n:ℂ)*w‖ := by
    apply (hilger_separation hd hl hc (hr.trans hw) n).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact div_le_div_of_nonneg_left (by positivity) hrpos hw.le
  have reg (w : ℂ) (hw : w ∈ U) (n : ℕ) : 1+(μ n:ℂ)*w ≠ 0 := by
    intro he
    have h := sep w hw n
    rw [he,norm_zero,mul_zero] at h
    nlinarith [mul_nonneg (hd.trans_le (hl n)).le hc]
  have dk (n : ℕ) : DifferentiableOn ℂ (fun w => kernel μ w n) U := by
    induction n with
    | zero => exact differentiableOn_const _
    | succ n ih => exact ih.div (by fun_prop) (fun w hw => reg w hw n)
  have dt (n : ℕ) : DifferentiableOn ℂ (fun w => term μ w f n) U :=
    (differentiableOn_const _).mul (dk (n+1))
  exact (Complex.differentiableOn_tsum_of_summable_norm
    ((summable_geometric_of_lt_one hq hq1).mul_left (H*M)) dt op
    (fun n w hw => term_norm_bound (fun k => hd.trans_le (hl k)) hu hc hM hq hq1
      (sep w hw) hf n)).analyticAt (op.mem_nhds hrz)

/-- Corrected boundedness on exterior sets separated from the growth circle. -/
theorem separated_transform_bound {μ : ℕ → ℝ} {d H c M r : ℝ} {f : ℕ → ℂ}
    (hd : 0 < d) (hl : ∀ n, d ≤ μ n) (hu : ∀ n, μ n ≤ H)
    (hc : 0 ≤ c) (hM : 0 ≤ M) (hgap : 1+d*c < r)
    (hf : ∀ n, ‖f n‖ ≤ M*growth μ c n) (z : ℂ) (hz : r ≤ ‖1+(d:ℂ)*z‖) :
    ‖transform μ z f‖ ≤ H*M*(1-(1+d*c)/r)⁻¹ := by
  let q := (1+d*c)/r
  have hr := lt_trans (by positivity : 0 < 1+d*c) hgap
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := (div_lt_one hr).2 hgap
  have sep (n : ℕ) : 1+μ n*c ≤ q*‖1+(μ n:ℂ)*z‖ := by
    apply (hilger_separation hd hl hc (hgap.trans_le hz) n).trans
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hr hz) (norm_nonneg _)
  have bound := term_norm_bound (fun n => hd.trans_le (hl n)) hu hc hM hq hq1 sep hf
  have summ := absolute_convergence (fun n => hd.trans_le (hl n)) hu hc hM hq hq1 sep hf
  have geom := (hasSum_geometric_of_lt_one hq hq1).mul_left (H*M)
  exact (norm_tsum_le_tsum_norm summ).trans ((summ.tsum_le_tsum bound geom.summable).trans_eq geom.tsum_eq)

end
end LaplaceRevisited
