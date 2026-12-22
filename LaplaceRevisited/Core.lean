import LaplaceRevisited.Domain
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace LaplaceRevisited
noncomputable section
open Finset Filter
open scoped Topology

/-- The unit grid transform in the reciprocal coordinate w = 1/(1+z). -/
def seriesTerm (w : ℂ) (f : ℕ → ℂ) (n : ℕ) := f n * w^(n+1)
def series (w : ℂ) (f : ℕ → ℂ) := ∑' n, seriesTerm w f n

theorem unit_kernel (z : ℂ) (n : ℕ) : kernel (fun _ => 1) z n = ((1+z)⁻¹)^n := by
  induction n with
  | zero => simp [kernel]
  | succ n ih => simp [kernel, ih, pow_succ, div_eq_mul_inv]

theorem unit_transform (z : ℂ) (f : ℕ → ℂ) :
    transform (fun _ => 1) z f = series (1+z)⁻¹ f := by
  simp [transform, term, unit_kernel, series, seriesTerm]

theorem exponential_sum (a w : ℂ) (h : ‖a*w‖ < 1) :
    HasSum (seriesTerm w (fun n => a^n)) (w * (1-a*w)⁻¹) := by
  convert (hasSum_geometric_of_norm_lt_one h).mul_left w using 1
  ext n
  simp [seriesTerm,mul_pow,pow_succ]
  ring

/-- Exact transform along z = 1 + 1/r. Its values have no finite upper bound. -/
theorem unbounded_on_domain (B : ℝ) :
    ∃ z : ℝ, 1 < z ∧ B < ‖transform (fun _ => 1) z (fun n => (2:ℂ)^n)‖ := by
  let r := |B|+1
  have hr : 0 < r := by dsimp [r]; positivity
  let z := 1 + 1/r
  have hz : 1 < z := by dsimp [z]; linarith [one_div_pos.mpr hr]
  have hd : 0 < 1+z := by linarith
  have hw : ‖(2:ℂ)*(1+(z:ℂ))⁻¹‖ < 1 := by
    rw [show (2:ℂ)*(1+(z:ℂ))⁻¹ = ((2 * (1+z)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    rw [← div_eq_mul_inv, div_lt_one hd]
    linarith
  refine ⟨z,hz,?_⟩
  rw [unit_transform,series,(exponential_sum _ _ hw).tsum_eq]
  have val : ((1+(z:ℂ))⁻¹ * (1-2*(1+(z:ℂ))⁻¹)⁻¹) = (r:ℂ) := by
    norm_cast
    have he : 1-2*(1+z)⁻¹ = (1/r)/(1+z) := by
      field_simp [hd.ne',hr.ne']
      dsimp [z]
      field_simp
      ring
    rw [he, inv_div]
    field_simp [hd.ne', hr.ne']
  rw [val,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  dsimp [r]
  linarith [le_abs_self B]

/-- Definition 2.2 on the unit grid, including the shift by one sample. -/
def convolution (f g : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => ∑ k ∈ range (n+1), f k * g (n-k)

theorem convolution_sum {f g : ℕ → ℂ} {w : ℂ}
    (hf : Summable fun n => ‖seriesTerm w f n‖)
    (hg : Summable fun n => ‖seriesTerm w g n‖) :
    HasSum (seriesTerm w (convolution f g)) (series w f * series w g) := by
  apply (hasSum_nat_add_iff' 1).1
  simp only [sum_range_one,seriesTerm,convolution,zero_mul,sub_zero]
  convert hasSum_sum_range_mul_of_summable_norm hf hg using 1 <;> try rfl
  ext n
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have he : n+1+1 = (k+1)+(n-k+1) := by have := mem_range.mp hk; omega
  simp only [seriesTerm,he,pow_add]
  ring

/-- The scattered Hilger impulse in Example 1.4. -/
def impulse (μ : ℕ → ℝ) (a : ℕ) (n : ℕ) : ℂ := if n=a then (μ a : ℂ)⁻¹ else 0

theorem impulse_transform (μ : ℕ → ℝ) (a : ℕ) (z : ℂ) (ha : μ a ≠ 0) :
    transform μ z (impulse μ a) = kernel μ z (a+1) := by
  unfold transform
  rw [tsum_eq_single a]
  · simp [term, impulse, ha]
  · intro n hn
    simp [term, impulse, hn]

/-- A one-sample delay in the reciprocal coordinate of the unit grid. -/
def delay (f : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => f n

theorem delay_sum {w A : ℂ} {f : ℕ → ℂ} (hf : HasSum (seriesTerm w f) A) :
    HasSum (seriesTerm w (delay f)) (A*w) := by
  apply (hasSum_nat_add_iff' 1).1
  simpa [seriesTerm, delay, pow_succ, mul_assoc] using hf.mul_right w

/-- F(z) = 1/(z(z+1)), with continuous rational shadow F itself.
Its inverse on the unit grid is the step switched on at n=1. -/
theorem delayed_step_sum {z : ℂ} (hz : z ≠ 0) (hd : 1+z ≠ 0) (hw : ‖(1+z)⁻¹‖ < 1) :
    HasSum (seriesTerm (1+z)⁻¹ (delay (fun _ => 1))) (1/(z*(z+1))) := by
  have h := exponential_sum 1 (1+z)⁻¹ (by simpa using hw)
  simp only [one_pow,one_mul] at h
  convert delay_sum h using 1
  have hsub : 1 - (1+z)⁻¹ ≠ 0 := by
    rw [sub_ne_zero]
    intro he
    have he' := congrArg (fun x : ℂ => x*(1+z)) he
    simp [hd] at he'
    exact hz (by linear_combination he')
  field_simp [hz,hd,hsub,show z+1 ≠ 0 by simpa [add_comm] using hd]
  ring

/-- At the sole regressive pole 0, the regular factor after removing 1/z
is (1+z)^n/(z+1), with value 1 for every n. -/
theorem regressive_residue (n : ℕ) :
    Tendsto (fun z : ℂ => (1+z)^n/(z+1)) (𝓝 0) (𝓝 1) := by
  have h : ContinuousAt (fun z : ℂ => (1+z)^n/(z+1)) 0 := by fun_prop (disch := norm_num)
  simpa using h.tendsto

theorem cancel_simple_pole (n : ℕ) (z : ℂ) (hz : z ≠ 0) :
    z * ((1+z)^n * (1/(z*(z+1)))) = (1+z)^n/(z+1) := by
  simp [div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm, hz]

/-- At z=2 the regressive-pole reconstruction and the actual transform disagree. -/
theorem inversion_mismatch :
    transform (fun _ => 1) 2 (fun _ => 1) = 1/2 ∧
    transform (fun _ => 1) 2 (delay (fun _ => 1)) = 1/6 := by
  have hw : ‖((1+(2:ℂ))⁻¹)‖ < 1 := by rw [norm_inv]; norm_num [← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_add]
  constructor
  · rw [unit_transform,series]
    have h := exponential_sum 1 (1+2)⁻¹ (by simpa using hw)
    simp only [one_pow,one_mul] at h
    rw [h.tsum_eq]
    norm_num
  · rw [unit_transform,series,(delayed_step_sum (z:=2) (by norm_num) (by norm_num) hw).tsum_eq]
    norm_num

/-- The test g ↦ g ∘ σ on ℕ forgets g(0). Hence the evaluation rule in
Section 3 cannot be a functional on the shifted test alone on this scale.
Both witnesses have finite support. -/
theorem no_origin_evaluation_on_shifted_tests :
    ¬ ∃ D : (ℕ → ℝ) → ℝ, ∀ g : ℕ → ℝ, (∀ᶠ n in atTop, g n = 0) →
      D (fun n => g (n+1)) = g 0 := by
  rintro ⟨D,h⟩
  have h0 := h (fun _ => 0) (by simp)
  have h1 := h (fun n => if n=0 then 1 else 0) (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [show n ≠ 0 by omega])
  simp at h0 h1
  linarith

/-- Section 4. Finite-grid Green representation for homogeneous boundary
conditions: applying the discrete operator to a column superposition. -/
theorem green_superposition {N : ℕ} (L : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ))
    (μ : Fin N → ℂ) (G : Fin N → (Fin N → ℂ)) (v : Fin N → ℂ)
    (hμ : ∀ i, μ i ≠ 0) (jump : ∀ j i, L (G j) i = if i=j then (μ j)⁻¹ else 0) :
    L (∑ j, (μ j * v j) • G j) = v := by
  classical
  ext i
  simp [map_sum, Finset.sum_apply, jump]
  field_simp [hμ i]

/-- Example 1.1: the quadratic time-scale monomial obtained by discrete
integration of the elapsed time. -/
theorem quadratic_monomial (μ : ℕ → ℝ) (n : ℕ) :
    2 * (∑ j ∈ range n, μ j * ∑ i ∈ range j, μ i) =
    (∑ i ∈ range n, μ i)^2 - ∑ i ∈ range n, (μ i)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ (f := μ), sum_range_succ (f := fun i => (μ i)^2)]
    nlinarith only [ih]

/-- Summation by parts, including both endpoints, for the forward derivative
on a variable grid. This finite identity precedes Theorem 1.3. -/
def forward (μ : ℕ → ℝ) (f : ℕ → ℂ) (n : ℕ) := (f (n+1)-f n)/(μ n:ℂ)

theorem finite_derivative (μ : ℕ → ℝ) (z : ℂ) (f : ℕ → ℂ)
    (hm : ∀ n, μ n ≠ 0) (hr : ∀ n, 1+(μ n:ℂ)*z ≠ 0) (N : ℕ) :
    ∑ n ∈ range N, term μ z (forward μ f) n =
      f N * kernel μ z N - f 0 + z * ∑ n ∈ range N, term μ z f n := by
  induction N with
  | zero => simp [kernel]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,ih]
    have step : term μ z (forward μ f) n = f (n+1)*kernel μ z (n+1) -
        f n * kernel μ z n + z * term μ z f n := by
      simp only [term, forward, kernel]
      have hμ : (μ n:ℂ) ≠ 0 := by exact_mod_cast hm n
      field_simp [hr n,hμ]
      ring
    rw [step]
    ring

theorem derivative_transform (μ : ℕ → ℝ) (z : ℂ) (f : ℕ → ℂ)
    (hm : ∀ n, μ n ≠ 0) (hr : ∀ n, 1+(μ n:ℂ)*z ≠ 0)
    (sf : Summable (term μ z f)) (sd : Summable (term μ z (forward μ f)))
    (boundary : Tendsto (fun n => f n * kernel μ z n) atTop (𝓝 0)) :
    transform μ z (forward μ f) = z * transform μ z f - f 0 := by
  have h := (boundary.sub_const (f 0)).add (sf.hasSum.tendsto_sum_nat.const_mul z)
  simp_rw [← finite_derivative μ z f hm hr] at h
  unfold transform
  calc
    _ = 0 - f 0 + z * ∑' n, term μ z f n := tendsto_nhds_unique sd.hasSum.tendsto_sum_nat h
    _ = _ := by ring

/-- An inverse for a simple pole, proved from the grid recurrence. -/
def exponential (μ : ℕ → ℝ) (a : ℂ) : ℕ → ℂ
  | 0 => 1
  | n+1 => exponential μ a n * (1+(μ n:ℂ)*a)

theorem exponential_growth (μ : ℕ → ℝ) (a : ℂ) (hm : ∀ n, 0 ≤ μ n) (n : ℕ) :
    ‖exponential μ a n‖ ≤ growth μ ‖a‖ n := by
  induction n with
  | zero => simp [exponential,growth]
  | succ n ih =>
    simp only [exponential,growth,norm_mul]
    apply mul_le_mul ih _ (norm_nonneg _) (growth_nonneg hm (norm_nonneg _) n)
    simpa [norm_mul, Real.norm_eq_abs,abs_of_nonneg (hm n)] using
      norm_add_le (1:ℂ) ((μ n:ℂ)*a)

theorem boundary_zero {μ : ℕ → ℝ} {d : ℝ} {z : ℂ} {f : ℕ → ℂ}
    (hd : 0 < d) (hl : ∀ n, d ≤ μ n) (hr : ∀ n, 1+(μ n:ℂ)*z ≠ 0)
    (sf : Summable (term μ z f)) : Tendsto (fun n => f n * kernel μ z n) atTop (𝓝 0) := by
  have hm (n : ℕ) := hd.trans_le (hl n)
  have lim := sf.tendsto_atTop_zero
  have hbound (n : ℕ) : ‖f n * kernel μ z n‖ ≤
      ((1/d)+‖z‖) * ‖term μ z (f) n‖ := by
    have hh := hm n
    have e : f n * kernel μ z n =
        ((μ n:ℂ)⁻¹ + z) * term μ z (f) n := by
      simp only [term,kernel]
      field_simp [hr n,show (μ n:ℂ) ≠ 0 by exact_mod_cast hh.ne']
    rw [e,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (norm_add_le _ _).trans
    simp only [norm_inv, Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,one_div]
    gcongr
    exact hl n
  exact squeeze_zero_norm hbound (by simpa using lim.norm.const_mul (1/d+‖z‖))

theorem simple_pole_transform {μ : ℕ → ℝ} {d H : ℝ} {z a : ℂ}
    (hd : 0 < d) (hl : ∀ n, d ≤ μ n) (hu : ∀ n, μ n ≤ H)
    (hz : 1+d*‖a‖ < ‖1+(d:ℂ)*z‖) (hne : z ≠ a)
    (hr : ∀ n, 1+(μ n:ℂ)*z ≠ 0) :
    transform μ z (exponential μ a) = 1/(z-a) := by
  have hm (n : ℕ) := hd.trans_le (hl n)
  have sf := domain_convergence hd hl hu (norm_nonneg a) zero_le_one hz
    (f := exponential μ a) (fun n => by simpa using exponential_growth μ a (fun k => (hm k).le) n)
  have bd := boundary_zero hd hl hr sf.of_norm
  have dval : forward μ (exponential μ a) = fun n => a * exponential μ a n := by
    funext n
    simp only [forward,exponential]
    field_simp [show (μ n:ℂ) ≠ 0 by exact_mod_cast (hm n).ne']
    ring
  have terms : term μ z (forward μ (exponential μ a)) =
      fun n => a * term μ z (exponential μ a) n := by
    funext n
    simp [term,dval]
    ring
  have deriv := derivative_transform μ z (exponential μ a) (fun n => (hm n).ne') hr
    sf.of_norm (by rw [terms]; exact sf.of_norm.mul_left a) bd
  unfold transform at *
  rw [terms,tsum_mul_left] at deriv
  simp only [exponential] at deriv
  apply (eq_div_iff (sub_ne_zero.mpr hne)).2
  linear_combination -deriv

/-- Example 2.3's displayed expression at t=0, using the zero integrals,
cos(0)=1, sin(0)=0 and e(0,0)=1. -/
def example23Initial (a b : ℝ) :=
  ((a-1)*b^3+2*a^3*b)/(2*a^2*(a^2+b^2)*(a^4+b^2)) + b/(a^2+b^2)^2

theorem example23_initial_mismatch (f g : ℕ → ℂ) :
    convolution f g 0 = 0 ∧ example23Initial 1 1 = 1/2 := by
  constructor
  · rfl
  · norm_num [example23Initial]

/-- Correct partial fractions for the rational function in Example 2.3. -/
theorem example23_partial_fractions (z a b : ℂ) (hz : z ≠ b)
    (hq : z^2+a^2 ≠ 0) (ha : a^2+b^2 ≠ 0) :
    z / ((z^2+a^2)^2*(z-b)) =
      (b/(a^2+b^2)^2)/(z-b) - (b*(z+b)/(a^2+b^2)^2)/(z^2+a^2)
      + ((a^2-b*z)/(a^2+b^2))/(z^2+a^2)^2 := by
  field_simp [sub_ne_zero.mpr hz,hq,ha]
  ring

/-- No ordinary signal acts as a convolution identity at the origin. -/
theorem no_function_identity : ¬ ∃ e, ∀ f : ℕ → ℂ, convolution e f = f := by
  rintro ⟨e,h⟩
  have bad := congrFun (h (fun _ => 1)) 0
  norm_num [convolution] at bad

/-- For equal growth rates the convolution of the two extremal exponentials
has a factor n. A bound with exactly the same exponent fails. -/
theorem equal_rate_convolution (a : ℂ) (n : ℕ) :
    convolution (fun k => a^k) (fun k => a^k) (n+1) = (n+1:ℕ)*a^n := by
  simp only [convolution]
  calc
    _ = ∑ _k ∈ range (n+1), a^n := by
      apply sum_congr rfl
      intro k hk
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))]
    _ = _ := by simp

/-- Example 1.3, off-diagonal entry of the step for the triangular matrix
with diagonal 2,3 and upper-right entry 1. -/
theorem triangular_exponential_step (μ : ℕ → ℝ) (n : ℕ) :
    exponential μ 3 (n+1) - exponential μ 2 (n+1) =
    (1+(μ n:ℂ)*2)*(exponential μ 3 n - exponential μ 2 n) +
      (μ n:ℂ)*exponential μ 3 n := by simp only [exponential]; ring

/-- Section 4: with zero forcing the proposed Green integral is zero,
and a linear boundary form evaluated there cannot equal nonzero data. -/
theorem zero_forcing_boundary {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (B : V →ₗ[ℂ] ℂ) {a : ℂ} (ha : a ≠ 0) : B 0 ≠ a := by simpa using Ne.symm ha

end
end LaplaceRevisited
