import LaplaceAFTS.RationalDelay
import LaplaceRevisited.Delay

namespace LaplaceRevisited.AFTS
open Finset
open MeasureTheory
noncomputable section

/-- Definition 2.2 with the finite partial-fraction delay of Definition 2.1. -/
def rationalConvolution {ι : Type*} (T : TimeScale) (f : ℝ → ℂ) (S : Finset ι)
    (a b : ι → ℂ) (k : ι → ℕ) (t : ℝ) : ℂ :=
  T.deltaIntegral (fun u => f u * delayedPartialFraction T (T.σ u) S a b k t) 0 t

theorem rationalConvolution_node {ι : Type*} (T : TimeScale) (h₀ : (0 : ℝ) ∈ T)
    (f : ℝ → ℂ) (S : Finset ι) (a b : ι → ℂ) (k : ι → ℕ) (n : ℕ) :
    rationalConvolution T f S a b k (node T n) =
      gridConvolution (step T) (f ∘ node T)
        (fun j m => delayedPartialFraction T (node T (j+1)) S a b k (node T m)) n := by
  have hk (j : ℕ) : kernel (step T) 0 j = 1 := by
    induction j with
    | zero => rfl
    | succ j ih => simp [kernel, ih]
  have hzero : T.circleMinus (fun _ => (0 : ℂ)) = 0 := by
    funext u; simp [TimeScale.circleMinus]
  have he (g : ℝ → ℂ) : integrand T 0 g = g := by
    funext u; simp only [integrand, hzero, T.deltaExp_zero, mul_one]
  have h := partialSum_eq_deltaIntegral T h₀ (z := 0) T.isRegressive_zero
    (fun u => f u * delayedPartialFraction T (T.σ u) S a b k (node T n)) n
  simpa only [rationalConvolution, gridConvolution, term, Function.comp_apply, hk, mul_one,
    he, mul_assoc, node] using h.symm

/-- Absolute convergence and the convolution product for a type II left operand
and a finite partial-fraction right operand, on their common sufficient exterior. -/
theorem theorem_2_1_rational {ι : Type*} {T : TimeScale} {f : ℝ → ℂ} {d H cf M c : ℝ}
    (hf : TypeIIData T f d H cf M) (S : Finset ι) (a b : ι → ℂ) (k : ι → ℕ)
    (hc : 0 ≤ c) (ha : ∀ i ∈ S, ‖a i‖+1 ≤ c) {z : ℂ}
    (hz : 1+d*max cf c < ‖1+(d:ℂ)*z‖) :
    z ∈ convergenceDomain T (rationalConvolution T f S a b k) ∧
      laplaceIntegral T (rationalConvolution T f S a b k) z =
        laplaceIntegral T f z * laplaceIntegral T (partialFractionInverse T S a b k) z := by
  classical
  let μ := step T
  let D (j n : ℕ) := delayedPartialFraction T (node T (j+1)) S a b k (node T n)
  let A (p : ℕ × ℕ) := (μ p.1 : ℂ)*f (node T p.1)*term μ z (D p.1) p.2
  have extc (v : ℝ) (hv : v ≤ max cf c) : 1+d*v < ‖1+(d:ℂ)*z‖ :=
    lt_of_le_of_lt (add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left hv hf.d_pos.le)) hz
  have hzF := extc cf (le_max_left _ _)
  have hzC := extc c (le_max_right _ _)
  have hP i (hi : i ∈ S) := extc _ ((ha i hi).trans (le_max_right _ _))
  have hl (n : ℕ) : d ≤ μ n := hf.lower _ (node_mem T hf.zero_mem n)
  have hu (n : ℕ) : μ n ≤ H := hf.upper _ (node_mem T hf.zero_mem n)
  have reg := regressive_of_domain T hf.d_pos hf.lower hc hzC
  have hr (n : ℕ) : 1+(μ n:ℂ)*z ≠ 0 := by
    simpa only [μ, step, Complex.real_smul] using reg.one_add_mu_smul_ne_zero (node_mem T hf.zero_mem n)
  have sf := domain_convergence hf.d_pos hl hu hf.c_nonneg hf.M_nonneg hzF (sampled_growth hf)
  have samples (j : ℕ) := delayed_samples S a b k hf.zero_mem hf.d_pos hf.lower (j+1)
  have decomp (j n : ℕ) : D j n = ∑ i ∈ S, b i * poleColumn μ (a i) (k i) j n := by
    change (delayedPartialFraction _ _ _ _ _ _ ∘ node T) n = _
    rw [samples]
    by_cases h : j+1 ≤ n <;> simp [poleColumn, insertDelay, h, μ]
  have causal (j n : ℕ) (h : n ≤ j) : D j n = 0 := by
    rw [decomp]; simp [poleColumn,insertDelay,show ¬j+1 ≤ n by omega]
  have hs : Summable A := by
    have each (i) (hi : i ∈ S) := ((pole_convolution_absolute (a := a i) (k i) (f ∘ node T)
      hf.d_pos hl hu (hP i hi) sf).of_norm.mul_left (b i))
    apply (hasSum_sum (s := S) (fun i hi => (each i hi).hasSum)).summable.congr
    intro p
    simp only [A, term, decomp, Finset.mul_sum, Finset.sum_mul, Function.comp_apply]
    apply Finset.sum_congr rfl; intro i _; ring
  let C := rationalConvolution T f S a b k
  have row (n : ℕ) : (∑' j, A (j,n)) = term μ z (C ∘ node T) n := by
    rw [tsum_eq_sum (s := range n) (fun j hj => by
      simp [A,term,causal j n (Nat.le_of_not_gt (by simpa using hj))])]
    simp only [C, Function.comp_apply, rationalConvolution_node T hf.zero_mem,
      gridConvolution, A, D, term, Finset.mul_sum, Finset.sum_mul, μ]
    apply Finset.sum_congr rfl; intro j _; ring
  let G := ∑ i ∈ S, b i * (z-a i)⁻¹^(k i+1)
  have col (j : ℕ) : (∑' n, A (j,n)) = term μ z (f ∘ node T) j * G := by
    have tail := rational_inversion (μ := shiftedGrid μ (j+1)) S a b k hf.d_pos
      (fun n => hl _) (fun n => hu _) hP (fun i hi => ne_pole_of_exterior hf.d_pos (ha i hi) hzC)
      (fun n => hr _)
    have shift : transform μ z (D j) = kernel μ z (j+1)*G := by
      change transform μ z (delayedPartialFraction _ _ _ _ _ _ ∘ node T) = _
      rw [samples]; exact (causal_shift_sum (j+1) tail).tsum_eq
    simp only [A, tsum_mul_left]
    change _ * transform μ z (D j) = _
    rw [shift]; simp only [term, Function.comp_apply]; ring
  have sr := hs.prod_symm.hasSum.prod_fiberwise (fun n => (hs.prod_symm.prod_factor n).hasSum)
  have sc : Summable (term μ z (C ∘ node T)) := sr.summable.congr row
  have bridge := integral_of_summable_terms T hf.zero_mem C hf.d_pos hf.lower reg sc.norm
  refine ⟨⟨reg, bridge.1⟩, ?_⟩
  rw [laplaceIntegral_eq_transform hf hzF, theorem_1_4_rational T S a b k hf.zero_mem
    hf.d_pos hf.lower hf.upper hc ha hzC]
  change (∫ t in Set.Ici 0, integrand T z C t ∂T.deltaMeasure) = _
  rw [← bridge.2.1]
  change (∑' n, term μ z (C ∘ node T) n) = _ * G
  calc
    _ = ∑' n, ∑' j, A (j,n) := tsum_congr fun n => (row n).symm
    _ = ∑' j, ∑' n, A (j,n) := Summable.tsum_comm (f := fun j n => A (j,n)) hs
    _ = ∑' j, term μ z (f ∘ node T) j * G := tsum_congr col
    _ = _ := tsum_mul_right

/-- The convolution product in AFTS's improper-transform relation. -/
theorem hasLaplace_rationalConvolution {ι : Type*} {T : TimeScale} {f : ℝ → ℂ} {d H cf M c : ℝ}
    (hf : TypeIIData T f d H cf M) (S : Finset ι) (a b : ι → ℂ) (k : ι → ℕ)
    (hc : 0 ≤ c) (ha : ∀ i ∈ S, ‖a i‖+1 ≤ c) {z : ℂ}
    (hz : 1+d*max cf c < ‖1+(d:ℂ)*z‖) :
    TimeScale.Laplace.HasLaplace T (rationalConvolution T f S a b k) z
      (laplaceIntegral T f z * laplaceIntegral T (partialFractionInverse T S a b k) z) := by
  obtain ⟨dom, value⟩ := theorem_2_1_rational hf S a b k hc ha hz
  rw [← value]
  exact hasLaplace_of_mem_convergenceDomain dom

end
end LaplaceRevisited.AFTS

