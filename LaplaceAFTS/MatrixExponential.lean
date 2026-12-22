import LaplaceAFTS.Values
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Example 1.3. Forward propagation needs no inverse of a step matrix.
All transforms below use the shifted AFTS kernel entry by entry. -/
namespace LaplaceRevisited.AFTS.MatrixExponential
open Finset Filter Set MeasureTheory
open scoped Topology
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Mat (ι : Type*) := Matrix ι ι ℂ

def steps (μ : ℕ → ℝ) (A : Mat ι) : ℕ → Mat ι
  | 0 => 1
  | n+1 => steps μ A n + (μ n : ℂ) • (A * steps μ A n)

def fundamental (T : TimeScale) (A : Mat ι) : ℝ → Mat ι :=
  Function.extend (node T) (steps (step T) A) (fun _ => 0)

variable {T : TimeScale} {d H c : ℝ}

theorem fundamental_node (h₀ : (0 : ℝ) ∈ T) (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t)
    (A : Mat ι) (n : ℕ) : fundamental T A (node T n) = steps (step T) A n := by
  have inc : StrictMono (node T) := strictMono_nat_of_lt_succ fun j =>
    sub_pos.mp (hd.trans_le (hl _ (node_mem T h₀ j)))
  exact inc.injective.extend_apply _ _ n

/-- The sampled product actually solves the AFTS matrix initial-value problem. -/
theorem fundamental_ivp (h₀ : (0 : ℝ) ∈ T) (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t)
    (A : Mat ι) : fundamental T A 0 = 1 ∧ ∀ t ∈ T, 0 ≤ t → ∀ i j,
      T.HasDeltaDerivAt (fun s => fundamental T A s i j) ((A * fundamental T A t) i j) t := by
  refine ⟨fundamental_node h₀ hd hl A 0, ?_⟩
  intro t ht ht₀ i j
  obtain ⟨n, rfl⟩ := exists_node_eq h₀ hd hl ht ht₀
  have hp := hd.trans_le (hl _ ht)
  apply (T.hasDeltaDerivAt_iff_of_isRightScattered ((T.isRightScattered_iff_mu_pos ht).2 hp)).2
  refine ⟨discrete_cont hd hl _ _ ht, ?_⟩
  rw [← show node T (n+1) = T.σ (node T n) from rfl]
  simp only [fundamental_node h₀ hd hl, steps, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Complex.real_smul, add_sub_cancel_left, Complex.ofReal_inv]
  change _ = (step T n : ℂ)⁻¹ * ((step T n : ℂ) * _)
  rw [inv_mul_cancel_left₀ (show (step T n : ℂ) ≠ 0 by exact_mod_cast hp.ne')]

theorem fundamental_unique (h₀ : (0 : ℝ) ∈ T) (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t)
    (A : Mat ι) (Y : ℝ → Mat ι) (hY : Y 0 = 1)
    (hD : ∀ t ∈ T, 0 ≤ t → ∀ i j, T.HasDeltaDerivAt (fun r => Y r i j) ((A * Y t) i j) t) :
    EqOn Y (fundamental T A) ((T : Set ℝ) ∩ Ici 0) := by
  intro t ht
  obtain ⟨n, rfl⟩ := exists_node_eq h₀ hd hl ht.1 ht.2
  rw [fundamental_node h₀ hd hl]
  clear ht
  have mono := monotone_nat_of_le_succ (f := node T) fun k => T.le_sigma _
  induction n with
  | zero => exact hY
  | succ n ih =>
    ext i j
    have h := (hD _ (node_mem T h₀ n) (mono (Nat.zero_le n)) i j).apply_sigma (node_mem T h₀ n)
    simpa only [node, Complex.real_smul, ih, steps, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul] using h

private theorem entry_bound (μ : ℕ → ℝ) (hm : ∀ n, 0 ≤ μ n) (A : Mat ι)
    (hc : 0 ≤ c) (rows : ∀ i, ∑ k, ‖A i k‖ ≤ c) (n : ℕ) :
    ∀ i j, ‖steps μ A n i j‖ ≤ growth μ c n := by
  induction n with
  | zero =>
    intro i j
    by_cases h : i = j <;> simp [steps, growth, Matrix.one_apply, h]
  | succ n ih =>
    intro i j
    have hg := growth_nonneg hm hc n
    have hmul : ‖(A * steps μ A n) i j‖ ≤ c * growth μ c n := calc
      _ ≤ ∑ k, ‖A i k * steps μ A n k j‖ := norm_sum_le _ _
      _ ≤ ∑ k, ‖A i k‖ * growth μ c n := by
        apply sum_le_sum; intro k _
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (ih k j) (norm_nonneg _)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (rows i) hg
    calc
      _ ≤ ‖steps μ A n i j‖ + ‖(μ n : ℂ) * (A * steps μ A n) i j‖ := norm_add_le _ _
      _ ≤ growth μ c n + μ n * (c * growth μ c n) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hm n)]
        exact add_le_add (ih i j) (mul_le_mul_of_nonneg_left hmul (hm n))
      _ = _ := by rw [growth]; ring

def entryTransform (T : TimeScale) (A : Mat ι) (z : ℂ) : Mat ι :=
  fun i j => laplaceIntegral T (fun t => fundamental T A t i j) z

/-- A row-sum bound gives a sufficient strict exterior simultaneously for all
entries, including matrices with singular forward factors I + μ(t)A. -/
theorem resolvent (h₀ : (0 : ℝ) ∈ T) (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t)
    (hu : ∀ t ∈ T, T.μ t ≤ H) (A : Mat ι) (hc : 0 ≤ c) (rows : ∀ i, ∑ k, ‖A i k‖ ≤ c)
    {z : ℂ} (hz : 1+d*c < ‖1+(d:ℂ)*z‖) :
    (∀ i j, IntegrableOn (integrand T z (fun t => fundamental T A t i j)) (Ici 0) T.deltaMeasure) ∧
    entryTransform T A z = (z • (1 : Mat ι) - A)⁻¹ := by
  let μ := step T
  let Y := steps μ A
  let S := entryTransform T A z
  have low (n : ℕ) : d ≤ μ n := hl _ (node_mem T h₀ n)
  have pos (n : ℕ) := hd.trans_le (low n)
  have bound := entry_bound μ (fun n => (pos n).le) A hc rows
  have data (i j : ι) : TypeIIData T (fun t => fundamental T A t i j) d H c 1 :=
    data_of_sample_bound h₀ hd hl hu hc zero_le_one (fun n => by
      simpa [fundamental_node h₀ hd hl] using bound n i j)
  refine ⟨fun i j => (theorem_1_1 T h₀ _ hd hl hu hc zero_le_one hz (data i j).growth_bound).1, ?_⟩
  have series (i j : ι) : HasSum (term μ z (fun n => Y n i j)) (S i j) := by
    have eqn : (fun t => fundamental T A t i j) ∘ node T = fun n => Y n i j :=
      funext fun n => congrArg (fun B : Mat ι => B i j) (fundamental_node h₀ hd hl A n)
    change HasSum _ (laplaceIntegral T _ z)
    rw [laplaceIntegral_eq_transform (data i j) hz, eqn]
    apply Summable.hasSum
    exact (domain_convergence hd low (fun n => hu _ (node_mem T h₀ n)) hc zero_le_one hz
      (fun n => by simpa using bound n i j)).of_norm
  have hr (n : ℕ) : 1+(μ n:ℂ)*z ≠ 0 := by
    simpa only [Complex.real_smul] using
      (regressive_of_domain T hd hl hc hz).one_add_mu_smul_ne_zero (node_mem T h₀ n)
  symm
  apply Matrix.inv_eq_right_inv
  change (z • (1 : Mat ι) - A) * S = 1
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  ext i j
  have hsum := hasSum_sum (s := Finset.univ) (fun k _ => (series k j).mul_left (A i k))
  have heq (n : ℕ) : (∑ k, A i k * term μ z (fun l => Y l k j) n) =
      term μ z (forward μ (fun l => Y l i j)) n := by
    have hm : (μ n : ℂ) ≠ 0 := by exact_mod_cast (pos n).ne'
    have hD : forward μ (fun l => Y l i j) n = (A * Y n) i j := by
      change ((Y n i j + (μ n : ℂ) * (A * Y n) i j) - Y n i j) / (μ n : ℂ) = _
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hm]
    simp only [term, hD, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    apply sum_congr rfl; intro k _; ring
  have derivSeries : HasSum (term μ z (forward μ (fun l => Y l i j))) ((A*S) i j) := by
    rw [Matrix.mul_apply]
    convert hsum using 1
    exact funext fun n => (heq n).symm
  have sf := (series i j).summable
  have iden := derivative_transform μ z (fun n => Y n i j) (fun n => (pos n).ne') hr sf
    derivSeries.summable (boundary_zero hd low hr sf)
  change z * S i j - (A*S) i j = (1 : Mat ι) i j
  change (∑' n, _) = z * (∑' n, _) - (1 : Mat ι) i j at iden
  rw [derivSeries.tsum_eq, (series i j).tsum_eq] at iden
  linear_combination -iden

def triangular : Mat (Fin 2) := !![(2 : ℂ), 1; 0, 3]

/-- The displayed matrix in Example 1.3 at every nonnegative AFTS point. -/
theorem triangular_time (h₀ : (0 : ℝ) ∈ T) (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t)
    {t : ℝ} (ht : t ∈ T) (ht₀ : 0 ≤ t) :
    let E (a : ℂ) := T.deltaExp (fun _ => a) t 0
    fundamental T triangular t = !![E 2, E 3 - E 2; 0, E 3] := by
  have hr (a : ℝ) (ha : 0 ≤ a) : T.IsRegressive (fun _ => (a : ℂ)) := by
    apply T.isRegressive_ofReal
    refine ⟨T.isRdContinuous_const _, fun r _ => ?_⟩
    change 1 + T.μ r * a ≠ 0
    exact (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (T.mu_nonneg _) ha)).ne'
  have h2 : T.IsRegressive (fun _ => (2 : ℂ)) := by simpa using hr 2 (by norm_num)
  have h3 : T.IsRegressive (fun _ => (3 : ℂ)) := by simpa using hr 3 (by norm_num)
  obtain ⟨n, rfl⟩ := exists_node_eq h₀ hd hl ht ht₀
  rw [fundamental_node h₀ hd hl]
  clear ht ht₀
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [node, steps]
  | succ n ih =>
    simp only [steps, ih, node, T.deltaExp_sigma h2 (node_mem T h₀ n) h₀,
      T.deltaExp_sigma h3 (node_mem T h₀ n) h₀, Complex.real_smul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [triangular, step] <;> ring

/-- The triangular resolvent in the paper, on its algebraic domain. -/
theorem triangular_inverse (z : ℂ) (h2 : z ≠ 2) (h3 : z ≠ 3) :
    (z • (1 : Mat (Fin 2)) - triangular)⁻¹ =
      !![(z-2)⁻¹, ((z-2)*(z-3))⁻¹; 0, (z-3)⁻¹] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [triangular, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
    field_simp [sub_ne_zero.mpr h2, sub_ne_zero.mpr h3] <;> try ring

theorem triangular_transform (h₀ : (0 : ℝ) ∈ T) (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t)
    (hu : ∀ t ∈ T, T.μ t ≤ H) {z : ℂ} (hz : 1+d*3 < ‖1+(d:ℂ)*z‖) :
    entryTransform T triangular z = !![(z-2)⁻¹, ((z-2)*(z-3))⁻¹; 0, (z-3)⁻¹] := by
  have row (i : Fin 2) : ∑ k, ‖triangular i k‖ ≤ 3 := by
    fin_cases i <;> norm_num [triangular, Fin.sum_univ_two]
  rw [(resolvent h₀ hd hl hu triangular (by norm_num : (0:ℝ) ≤ 3) row hz).2]
  apply triangular_inverse
  all_goals
    rintro rfl
    have hnorm (a : ℝ) (ha : 0 ≤ a) : ‖1+(d:ℂ)*(a:ℂ)‖ = 1+d*a := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    first | rw [← Complex.ofReal_ofNat, hnorm 2 (by norm_num)] at hz
          | rw [← Complex.ofReal_ofNat, hnorm 3 (by norm_num)] at hz
    linarith

end
end LaplaceRevisited.AFTS.MatrixExponential
