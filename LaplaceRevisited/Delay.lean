import LaplaceRevisited.Shift
import LaplaceRevisited.Convolution
import LaplaceRevisited.Inversion
namespace LaplaceRevisited
noncomputable section
open Finset

/-- Delay the residue signal by recomputing the polynomial on the tail grid,
then extending by zero before the activation point. -/
def poleColumn (μ : ℕ → ℝ) (a : ℂ) (k s : ℕ) :=
  insertDelay (s+1) (residueSignal (shiftedGrid μ (s+1)) a k)

theorem pole_convolution {μ : ℕ → ℝ} {d H : ℝ} {z a : ℂ} (k : ℕ) (f : ℕ → ℂ)
    (hd : 0 < d) (hl : ∀ n, d ≤ μ n) (hu : ∀ n, μ n ≤ H)
    (hz : 1+d*(‖a‖+1) < ‖1+(d:ℂ)*z‖) (hne : z ≠ a) (hr : ∀ n, 1+(μ n:ℂ)*z ≠ 0)
    (absolute : Summable fun p : ℕ × ℕ =>
      ‖(μ p.1:ℂ)*f p.1*term μ z (poleColumn μ a k p.1) p.2‖) :
    transform μ z (gridConvolution μ f (poleColumn μ a k)) = transform μ z f * (z-a)⁻¹^(k+1) := by
  have main := repeated_pole_transform hd hl hu hz hne hr k
  have col (s : ℕ) : transform μ z (poleColumn μ a k s) =
      kernel μ z (s+1)*transform μ z (residueSignal μ a k) := by
    have sub := repeated_pole_transform (μ := shiftedGrid μ (s+1)) hd
      (fun i => hl _) (fun i => hu _) hz hne (fun i => hr _) k
    change _ = _*(∑' i, _)
    rw [main.tsum_eq]
    exact (causal_shift_sum (s+1) sub).tsum_eq
  rw [grid_convolution_product μ f (residueSignal μ a k) _ z
    (fun s n hn => by simp [poleColumn,insertDelay,show ¬s+1 ≤ n by omega]) col absolute]
  exact congrArg (fun t => transform μ z f * t) main.tsum_eq

/-- A uniform growth estimate on the shifted residue columns controls the double sum. -/
theorem pole_convolution_absolute_of_bound {μ : ℕ → ℝ} {d H c : ℝ} {z a : ℂ} (k : ℕ) (f : ℕ → ℂ)
    (hd : 0 < d) (hl : ∀ n, d ≤ μ n) (hu : ∀ n, μ n ≤ H)
    (hc : 0 ≤ c) (bound : ∀ s n, ‖residueSignal (shiftedGrid μ (s+1)) a k n‖ ≤ growth (shiftedGrid μ (s+1)) c n)
    (hz : 1+d*c < ‖1+(d:ℂ)*z‖) (sf : Summable fun n => ‖term μ z f n‖) :
    Summable fun p : ℕ × ℕ => ‖(μ p.1:ℂ)*f p.1*term μ z (poleColumn μ a k p.1) p.2‖ := by
  let q := (1+d*c)/‖1+(d:ℂ)*z‖
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := (div_lt_one (lt_trans (by positivity : 0 < 1+d*c) hz)).2 hz
  have geom := (summable_geometric_of_lt_one hq hq1).mul_left H
  let b (s n : ℕ) := ‖(μ s:ℂ)*f s*term μ z (poleColumn μ a k s) n‖
  have after (s n : ℕ) : b s (n+(s+1)) ≤ ‖term μ z f s‖*(H*q^n) := by
    let ν := shiftedGrid μ (s+1)
    have hν (i : ℕ) : d ≤ ν i := hl _
    have e : b s (n+(s+1)) =
        ‖term μ z f s‖*‖term ν z (residueSignal ν a k) n‖ := by
      have eq : term μ z (poleColumn μ a k s) (n+(s+1)) =
          kernel μ z (s+1)*term ν z (residueSignal ν a k) n := by
        let j := s+1
        change term μ z (insertDelay j _) (n+j) = kernel μ z j * _
        rw [Nat.add_comm n j]
        simp only [term,insertDelay,Nat.le_add_right,if_true,Nat.add_sub_cancel_left]
        rw [Nat.add_assoc (j) n 1,kernel_split]
        change (μ (j+n):ℂ)*_ * (_*_) = _*((μ (j+n):ℂ)*_*_)
        ring
      change ‖(μ s:ℂ)*f s*term μ z (poleColumn μ a k s) (n+(s+1))‖ = _
      rw [eq]
      simp only [term,norm_mul]
      ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have sig (i : ℕ) : ‖residueSignal ν a k i‖ ≤ 1*growth ν c i := by
      simpa only [one_mul] using bound s i
    simpa only [mul_one] using term_norm_bound (fun i => hd.trans_le (hν i)) (fun i => hu _)
      hc zero_le_one hq hq1 (hilger_separation hd hν hc hz) sig n
  have sb (s : ℕ) : Summable (b s) := (summable_nat_add_iff (s+1)).1
    (Summable.of_nonneg_of_le (fun i => norm_nonneg _) (after s) (geom.mul_left _))
  apply (summable_prod_of_nonneg (fun p => norm_nonneg _)).2
  refine ⟨sb,Summable.of_nonneg_of_le (fun s => tsum_nonneg (fun _ => norm_nonneg _)) ?_
    (sf.mul_right (∑' n, H*q^n))⟩
  intro s
  change (∑' n, b s n) ≤ _
  have front : ∑ i ∈ range (s+1), b s i = 0 := by
    apply sum_eq_zero
    intro i hi
    simp only [b,term,poleColumn,insertDelay,if_neg (not_le.mpr (mem_range.mp hi)),mul_zero,zero_mul,norm_zero]
  rw [← (sb s).sum_add_tsum_nat_add (s+1),front,zero_add,← tsum_mul_left]
  exact ((summable_nat_add_iff (s+1)).2 (sb s)).tsum_le_tsum (after s) (geom.mul_left _)

/-- The column estimate gives absolute convergence of the double series
for a residue signal and any absolutely transformable left operand. -/
theorem pole_convolution_absolute {μ : ℕ → ℝ} {d H : ℝ} {z a : ℂ} (k : ℕ) (f : ℕ → ℂ)
    (hd : 0 < d) (hl : ∀ n, d ≤ μ n) (hu : ∀ n, μ n ≤ H)
    (hz : 1+d*(‖a‖+1) < ‖1+(d:ℂ)*z‖) (sf : Summable fun n => ‖term μ z f n‖) :
    Summable fun p : ℕ × ℕ => ‖(μ p.1:ℂ)*f p.1*term μ z (poleColumn μ a k p.1) p.2‖ := by
  apply pole_convolution_absolute_of_bound k f hd hl hu (by positivity : 0 ≤ ‖a‖+1) _ hz sf
  intro s n
  exact residue_growth _ _ (fun j => (hd.trans_le (hl _)).le) n k

end
end LaplaceRevisited
