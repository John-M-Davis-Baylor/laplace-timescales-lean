import LaplaceRevisited.Core

namespace LaplaceRevisited
noncomputable section
open Finset

def shiftedGrid (μ : ℕ → ℝ) (j n : ℕ) := μ (j+n)
def insertDelay (j : ℕ) (f : ℕ → ℂ) (n : ℕ) := if j ≤ n then f (n-j) else 0

theorem kernel_split (μ : ℕ → ℝ) (z : ℂ) (j n : ℕ) :
    kernel μ z (j+n) = kernel μ z j * kernel (shiftedGrid μ j) z n := by
  induction n with
  | zero => simp [kernel]
  | succ n ih =>
    rw [Nat.add_succ,kernel,ih]
    simp [kernel,shiftedGrid,mul_div_assoc]

theorem causal_shift_sum {μ : ℕ → ℝ} {z v : ℂ} {f : ℕ → ℂ} (j : ℕ)
    (h : HasSum (term (shiftedGrid μ j) z f) v) :
    HasSum (term μ z (insertDelay j f)) (kernel μ z j * v) := by
  apply (hasSum_nat_add_iff' j).1
  have front : ∑ i ∈ range j, term μ z (insertDelay j f) i = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [term,insertDelay,not_le.mpr (mem_range.mp hi)]
  rw [front,sub_zero]
  convert h.mul_left (kernel μ z j) using 1
  ext n
  rw [Nat.add_comm n j]
  simp only [term,insertDelay,Nat.le_add_right,ite_true,Nat.add_sub_cancel_left,shiftedGrid]
  rw [Nat.add_assoc,kernel_split μ z j (n+1)]
  ring

end
end LaplaceRevisited
