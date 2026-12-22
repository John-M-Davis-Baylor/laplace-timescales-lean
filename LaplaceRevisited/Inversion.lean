import LaplaceRevisited.Core
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace LaplaceRevisited
noncomputable section
open Finset Polynomial

/-- The polynomial e_(a+X)(tₙ,0), expanded about the candidate pole a. -/
def expansion (μ : ℕ → ℝ) (a : ℂ) : ℕ → Polynomial ℂ
  | 0 => 1
  | n+1 => expansion μ a n * C (1+(μ n:ℂ)*a) + (expansion μ a n * C (μ n:ℂ))*X

/-- Coefficient of X⁻¹ in e_(a+X)(tₙ,0)/X^(k+1). -/
def residueSignal (μ : ℕ → ℝ) (a : ℂ) (k n : ℕ) := (expansion μ a n).coeff k

theorem residue_zero_order (μ : ℕ → ℝ) (a : ℂ) (n : ℕ) :
    residueSignal μ a 0 n = exponential μ a n := by
  induction n with
  | zero => simp [residueSignal,expansion,exponential]
  | succ n ih =>
    simpa only [residueSignal,expansion,coeff_add,coeff_mul_X_zero,add_zero,coeff_mul_C,exponential] using
      (congrArg (fun x => x*(1+(μ n:ℂ)*a)) ih)

theorem residue_step (μ : ℕ → ℝ) (a : ℂ) (k n : ℕ) :
    residueSignal μ a (k+1) (n+1) = residueSignal μ a (k+1) n * (1+(μ n:ℂ)*a) +
      residueSignal μ a k n * μ n := by simp only [residueSignal,expansion,coeff_add,coeff_mul_X,coeff_mul_C]

theorem residue_growth (μ : ℕ → ℝ) (a : ℂ) (hm : ∀ n, 0 ≤ μ n) (n k : ℕ) :
    ‖residueSignal μ a k n‖ ≤ growth μ (‖a‖+1) n := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [residueSignal,expansion,growth,Polynomial.coeff_one]
  | succ n ih =>
    have hh := hm n
    have gn := growth_nonneg hm (show 0 ≤ ‖a‖+1 by positivity) n
    have fac : ‖1+(μ n:ℂ)*a‖ ≤ 1+μ n*‖a‖ := by
      simpa [norm_mul,Real.norm_eq_abs,abs_of_nonneg hh] using norm_add_le (1:ℂ) ((μ n:ℂ)*a)
    have main (k : ℕ) := mul_le_mul (ih k) fac (norm_nonneg _) gn
    cases k with
    | zero =>
      have h0 := main 0
      simp only [residue_zero_order,exponential,norm_mul,growth] at h0 ⊢
      nlinarith [mul_nonneg gn hh]
    | succ k =>
      rw [residue_step,growth]
      apply (norm_add_le _ _).trans
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh]
      nlinarith [main (k+1),mul_le_mul_of_nonneg_right (ih k) hh]

/-- Repeated-pole inversion. The sufficient exterior domain is deliberately
uniform in the order of the pole. The proof uses the delta-derivative
recurrence, without any contour hypothesis. -/
theorem repeated_pole_transform {μ : ℕ → ℝ} {d H : ℝ} {a z : ℂ}
    (hd : 0 < d) (hl : ∀ n, d ≤ μ n) (hu : ∀ n, μ n ≤ H)
    (hz : 1+d*(‖a‖+1) < ‖1+(d:ℂ)*z‖) (hne : z ≠ a)
    (hr : ∀ n, 1+(μ n:ℂ)*z ≠ 0) (k : ℕ) :
    HasSum (term μ z (residueSignal μ a k)) ((z-a)⁻¹^(k+1)) := by
  have hm (n : ℕ) := hd.trans_le (hl n)
  have summ (j : ℕ) := (domain_convergence hd hl hu (show 0 ≤ ‖a‖+1 by positivity)
    zero_le_one hz (f := residueSignal μ a j) (fun n => by
    simpa using residue_growth μ a (fun n => (hm n).le) n j)).of_norm
  induction k with
  | zero =>
    convert (summ 0).hasSum using 1
    change _ = transform μ z (residueSignal μ a 0)
    simp only [show residueSignal μ a 0 = exponential μ a from funext (residue_zero_order μ a)]
    rw [simple_pole_transform hd hl hu (by linarith) hne hr]
    simp
  | succ k ih =>
    let y := residueSignal μ a (k+1)
    have td : term μ z (forward μ y) = fun n => a * term μ z y n +
        term μ z (residueSignal μ a k) n := by
      funext n
      simp only [term,forward,y,residue_step]
      field_simp [show (μ n:ℂ) ≠ 0 by exact_mod_cast (hm n).ne']
      ring
    have sd := ((summ (k+1)).hasSum.mul_left a).add ih
    rw [← td] at sd
    have deriv := derivative_transform μ z y (fun n => (hm n).ne') hr (summ (k+1))
      sd.summable (boundary_zero hd hl hr (summ (k+1)))
    have y0 : y 0 = 0 := by simp [y,residueSignal,expansion,Polynomial.coeff_one]
    rw [y0,sub_zero] at deriv
    change (∑' n, term μ z (forward μ y) n) = z*transform μ z y at deriv
    rw [sd.tsum_eq] at deriv
    change a*transform μ z y + (z-a)⁻¹^(k+1) = z*transform μ z y at deriv
    have eq : transform μ z y * (z-a) = (z-a)⁻¹^(k+1) := by linear_combination -deriv
    have res := (eq_div_iff (sub_ne_zero.mpr hne)).2 eq
    have result := (summ (k+1)).hasSum
    change HasSum _ (transform μ z y) at result
    rw [res] at result
    simpa only [pow_succ, div_eq_mul_inv] using result

/-- Invert a strictly proper rational function given in partial fractions.
Each summand is its Laurent-residue contribution on the grid. -/
theorem rational_inversion {μ : ℕ → ℝ} {d H : ℝ} {z : ℂ}
    {ι : Type*} (S : Finset ι) (a b : ι → ℂ) (k : ι → ℕ)
    (hd : 0 < d) (hl : ∀ n, d ≤ μ n) (hu : ∀ n, μ n ≤ H)
    (hz : ∀ i ∈ S, 1+d*(‖a i‖+1) < ‖1+(d:ℂ)*z‖) (hne : ∀ i ∈ S, z ≠ a i)
    (hr : ∀ n, 1+(μ n:ℂ)*z ≠ 0) :
    HasSum (term μ z (fun n => ∑ i ∈ S, b i*residueSignal μ (a i) (k i) n))
      (∑ i ∈ S, b i*(z-a i)⁻¹^(k i+1)) := by
  classical
  convert hasSum_sum (s := S) (fun i hi =>
    (repeated_pole_transform hd hl hu (hz i hi) (hne i hi) hr (k i)).mul_left (b i)) using 1
  ext n
  simp only [term,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Evaluating the local polynomial gives the actual Hilger exponential. -/
theorem expansion_eval (μ : ℕ → ℝ) (a w : ℂ) (n : ℕ) :
    (expansion μ a n).eval w = exponential μ (a+w) n := by
  induction n with
  | zero => simp [expansion,exponential]
  | succ n ih =>
    simp only [expansion,eval_add,eval_mul,eval_C,eval_X,ih,exponential]
    ring

/-- Example 1.2 decomposed into the two second-order pole contributions. -/
theorem sine_shadow_fraction (z a : ℂ) (ha : a ≠ 0)
    (hp : z-Complex.I*a ≠ 0) (hm : z+Complex.I*a ≠ 0) :
    z/(z^2+a^2)^2 = (1/(4*Complex.I*a)) *
      ((z-Complex.I*a)⁻¹^2 - (z+Complex.I*a)⁻¹^2) := by
  have fac : z^2+a^2 = (z-Complex.I*a)*(z+Complex.I*a) := by
    linear_combination a^2*Complex.I_sq
  rw [fac]
  field_simp [ha,hp,hm,Complex.I_ne_zero]
  ring

/-- At a zero pole these coefficients satisfy the defining recurrence
of all time-scale monomials. -/
theorem monomial_delta (μ : ℕ → ℝ) (k n : ℕ) (hm : μ n ≠ 0) :
    forward μ (residueSignal μ 0 (k+1)) n = residueSignal μ 0 k n := by
  simp [forward,residue_step,hm]

/-- Product rule in the spectral parameter, expressed using the first
Taylor coefficient of the time-scale exponential. -/
theorem first_coefficient (μ : ℕ → ℝ) (a : ℂ) (hr : ∀ j, 1+(μ j:ℂ)*a ≠ 0) (n : ℕ) :
    residueSignal μ a 1 n = exponential μ a n *
      ∑ j ∈ range n, (μ j:ℂ)/(1+(μ j:ℂ)*a) := by
  induction n with
  | zero => simp [residueSignal,expansion,coeff_one]
  | succ n ih =>
    rw [residue_step,residue_zero_order,ih,sum_range_succ,exponential]
    linear_combination -(exponential μ a n) *
      (div_mul_cancel₀ (μ n:ℂ) (hr n))

/-- Time-domain form of Example 1.2 via the two order-two residues.
U integrates 1/(1+(μα)^2) and V integrates μ/(1+(μα)^2). -/
theorem sine_shadow_time (μ : ℕ → ℝ) (α : ℝ) (hα : 0 < α) (n : ℕ) :
    let p := Complex.I * (α:ℂ)
    let E := exponential μ p n
    let F := exponential μ (-p) n
    let sine := (E-F)/(2*Complex.I)
    let cosine := (E+F)/2
    let U := ∑ j ∈ range n, (μ j:ℂ)/(1+((μ j:ℂ)*α)^2)
    let V := ∑ j ∈ range n, (μ j:ℂ)^2/(1+((μ j:ℂ)*α)^2)
    (residueSignal μ p 1 n - residueSignal μ (-p) 1 n)/(4*p) =
      sine/(2*α)*U - cosine/2*V := by
  dsimp only
  let p := Complex.I*(α:ℂ)
  have reg (t : ℝ) : 1+(t:ℂ)*p ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [p,Complex.mul_re,Complex.mul_im] at this
  have negreg (t : ℝ) : 1+(t:ℂ)*(-p) ≠ 0 := by simpa using reg (-t)
  let u (t : ℝ) : ℂ := t/(1+((t:ℂ)*α)^2)
  let v (t : ℝ) : ℂ := (t:ℂ)^2/(1+((t:ℂ)*α)^2)
  have rat (t : ℝ) : (t:ℂ)/(1+(t:ℂ)*p) = u t-p*v t := by
    have h : 1+((t:ℂ)*α)^2 ≠ 0 := by exact_mod_cast (show 1+(t*α)^2 ≠ 0 by positivity)
    dsimp only [u,v]
    rw [← mul_div_assoc,← sub_div,div_eq_div_iff (reg t) h]
    dsimp [p]
    linear_combination (t:ℂ)^3*(α:ℂ)^2*Complex.I_sq
  have rat' (t : ℝ) : (t:ℂ)/(1+(t:ℂ)*(-p)) = u t+p*v t := by
    have := rat (-t)
    simpa [u,v,neg_div,add_comm] using congrArg Neg.neg this
  rw [first_coefficient μ _ (fun j => reg (μ j)),first_coefficient μ _ (fun j => negreg (μ j))]
  change (_ * (∑ j ∈ range n, (μ j:ℂ)/(1+μ j*p)) -
    _ * (∑ j ∈ range n, (μ j:ℂ)/(1+μ j*(-p)))) / _ = _
  simp_rw [rat,rat']
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum]
  change (_*(_-p*_)-_*(_+p*_))/(4*p) = _/(2*α)*_ - _/2*_
  dsimp [p,u,v]
  field_simp [Complex.I_ne_zero,show (α:ℂ) ≠ 0 by exact_mod_cast hα.ne']
  ring

end
end LaplaceRevisited
