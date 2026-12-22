import LaplaceRevisited.Core
namespace LaplaceRevisited
noncomputable section
open Finset

/-- Causal convolution from Definition 2.2 with a delay column at each jump. -/
def gridConvolution (μ : ℕ → ℝ) (f : ℕ → ℂ) (D : ℕ → ℕ → ℂ) (n : ℕ) :=
  ∑ k ∈ range n, (μ k : ℂ)*f k*D k n

/-- Theorem 2.1 as a Fubini theorem. Support and the transform of each delay
column are explicit hypotheses for the chosen irregular-grid delay. -/
theorem grid_convolution_product (μ : ℕ → ℝ) (f g : ℕ → ℂ)
    (D : ℕ → ℕ → ℂ) (z : ℂ) (causal : ∀ k n, n ≤ k → D k n = 0)
    (shift : ∀ k, transform μ z (D k) = kernel μ z (k+1)*transform μ z g)
    (absolute : Summable fun p : ℕ × ℕ => ‖(μ p.1:ℂ)*f p.1*term μ z (D p.1) p.2‖) :
    transform μ z (gridConvolution μ f D) = transform μ z f * transform μ z g := by
  let a (k n : ℕ) := (μ k:ℂ)*f k*term μ z (D k) n
  have row (n : ℕ) : term μ z (gridConvolution μ f D) n = ∑' k, a k n := by
    rw [tsum_eq_sum (s := range n) (fun k hk => by
      have hnk : n ≤ k := Nat.le_of_not_gt (by simpa using hk)
      simp [a,term,causal k n hnk])]
    simp only [term,gridConvolution,Finset.mul_sum,Finset.sum_mul,a]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have col (k : ℕ) : (∑' n, a k n) = term μ z f k * transform μ z g := by
    simp only [a,tsum_mul_left]
    change (μ k:ℂ)*f k*transform μ z (D k) = _
    rw [shift]
    unfold term
    ring
  unfold transform at *
  simp_rw [row]
  exact (Summable.tsum_comm (f := a) absolute.of_norm).trans (by simp only [col,tsum_mul_right])

theorem convolution_comm (f g : ℕ → ℂ) : convolution f g = convolution g f := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    simp only [convolution]
    rw [← sum_range_reflect]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    simp [show n-(n-k)=k by omega,mul_comm]

theorem convolution_head (f g : ℕ → ℂ) (n : ℕ) :
    convolution f g (n+1) = f 0*g n + convolution (fun j => f (j+1)) g n := by
  cases n with
  | zero => simp [convolution]
  | succ n =>
    change (∑ i ∈ range ((n+1)+1), _) = _ + ∑ i ∈ range (n+1), _
    rw [sum_range_succ']
    simp [add_comm]

theorem convolution_linear_left (c : ℂ) (f g h : ℕ → ℂ) :
    convolution (fun i => c*f i + g i) h =
      fun n => c*convolution f h n + convolution g h n := by
  funext n
  cases n with
  | zero => simp [convolution]
  | succ n => simp [convolution,add_mul,sum_add_distrib,mul_assoc,mul_sum]

theorem convolution_assoc (f g h : ℕ → ℂ) :
    convolution (convolution f g) h = convolution f (convolution g h) := by
  funext n
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [convolution_head,convolution_head f]
    change 0 * _ + _ = _
    simp only [zero_mul,zero_add]
    simp_rw [convolution_head f g]
    rw [convolution_linear_left]
    exact congrArg (fun u => f 0*convolution g h n + u) (ih (fun j => f (j+1)))

end
end LaplaceRevisited
