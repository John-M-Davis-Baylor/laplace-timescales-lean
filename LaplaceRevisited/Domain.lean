import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The unilateral transform on a scattered grid starting at 0.
Index n denotes the point tₙ, with tₙ₊₁ − tₙ = μ n. -/
namespace LaplaceRevisited
noncomputable section
open Finset Filter
open scoped Topology

def kernel (μ : ℕ → ℝ) (z : ℂ) : ℕ → ℂ
  | 0 => 1
  | n+1 => kernel μ z n / (1 + μ n * z)

def growth (μ : ℕ → ℝ) (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => growth μ c n * (1 + μ n * c)

/-- Equation (1.1). The forward jump in the integrand is essential. -/
def term (μ : ℕ → ℝ) (z : ℂ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  μ n * f n * kernel μ z (n+1)

def transform (μ : ℕ → ℝ) (z : ℂ) (f : ℕ → ℂ) : ℂ := ∑' n, term μ z f n

/-- Lemma 1.1 in multiplicative Hilger coordinates. -/
theorem hilger_ratio {a b : ℂ} (h : ‖a‖ < ‖b‖) (ha : a ≠ 0) :
    0 < ‖a / b‖ ∧ ‖a / b‖ < 1 := by
  have hb := lt_trans (norm_pos_iff.mpr ha) h
  rw [norm_div]
  exact ⟨div_pos (norm_pos_iff.mpr ha) hb, (div_lt_one hb).2 h⟩

theorem growth_nonneg {μ : ℕ → ℝ} {c : ℝ} (hm : ∀ n, 0 ≤ μ n) (hc : 0 ≤ c) (n : ℕ) :
    0 ≤ growth μ c n := by
  induction n with
  | zero => simp [growth]
  | succ n ih => exact mul_nonneg ih (by have := hm n; positivity)

/-- Theorem 1.1 with the uniform separation from the growth boundary made explicit. -/
theorem term_norm_bound {μ : ℕ → ℝ} {z : ℂ} {c M H q : ℝ} {f : ℕ → ℂ}
    (hm : ∀ n, 0 < μ n) (hH : ∀ n, μ n ≤ H) (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hq : 0 ≤ q) (hq1 : q < 1)
    (sep : ∀ n, 1 + μ n * c ≤ q * ‖1 + (μ n : ℂ) * z‖)
    (hf : ∀ n, ‖f n‖ ≤ M * growth μ c n) (n : ℕ) : ‖term μ z f n‖ ≤ (H*M)*q^n := by
  have factor (n : ℕ) : 1 ≤ ‖1 + (μ n : ℂ) * z‖ := by
    have h := sep n
    have h' := mul_le_mul_of_nonneg_right hq1.le (norm_nonneg (1 + (μ n : ℂ) * z))
    nlinarith [mul_nonneg (hm n).le hc]
  have bound (n : ℕ) : growth μ c n * ‖kernel μ z n‖ ≤ q ^ n := by
    induction n with
    | zero => simp [growth,kernel]
    | succ n ih =>
      simp only [growth,kernel,norm_div,pow_succ]
      have hd : 0 < ‖1 + (μ n : ℂ) * z‖ := lt_of_lt_of_le zero_lt_one (factor n)
      rw [← mul_div_assoc, div_le_iff₀ hd]
      calc
        _ = (growth μ c n * ‖kernel μ z n‖) * (1 + μ n * c) := by ring
        _ ≤ q ^ n * (q * ‖1 + (μ n : ℂ) * z‖) :=
          mul_le_mul ih (sep n) (by have := hm n; positivity) (pow_nonneg hq n)
        _ = _ := by ring
  simp only [term,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hm n),kernel,norm_div]
  have hs : ‖kernel μ z n‖ / ‖1 + (μ n : ℂ) * z‖ ≤ ‖kernel μ z n‖ :=
    div_le_self (norm_nonneg _) (factor n)
  calc
    _ ≤ (H * (M * growth μ c n)) * ‖kernel μ z n‖ := by
      have hn := (hm n).le.trans (hH n)
      exact mul_le_mul (mul_le_mul (hH n) (hf n) (norm_nonneg _) hn) hs
        (div_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg hn ((norm_nonneg _).trans (hf n)))
    _ = (H*M) * (growth μ c n * ‖kernel μ z n‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (bound n) (mul_nonneg ((hm n).le.trans (hH n)) hM)

theorem absolute_convergence {μ : ℕ → ℝ} {z : ℂ} {c M H q : ℝ} {f : ℕ → ℂ}
    (hm : ∀ n, 0 < μ n) (hH : ∀ n, μ n ≤ H) (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hq : 0 ≤ q) (hq1 : q < 1)
    (sep : ∀ n, 1 + μ n * c ≤ q * ‖1 + (μ n : ℂ) * z‖)
    (hf : ∀ n, ‖f n‖ ≤ M * growth μ c n) : Summable (fun n => ‖term μ z f n‖) := by
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (term_norm_bound hm hH hc hM hq hq1 sep hf)
    ((summable_geometric_of_lt_one hq hq1).mul_left (H*M))

/-- On a scattered scale the strict Hilger inequality at a positive lower
graininess bound d gives a single contraction ratio for every later step. -/
theorem hilger_separation {μ : ℕ → ℝ} {d c : ℝ} {z : ℂ}
    (hd : 0 < d) (hl : ∀ n, d ≤ μ n) (hc : 0 ≤ c) (hz : 1+d*c < ‖1+(d:ℂ)*z‖)
    (n : ℕ) : 1+μ n*c ≤ ((1+d*c)/‖1+(d:ℂ)*z‖)*‖1+(μ n:ℂ)*z‖ := by
  let D := ‖1+(d:ℂ)*z‖
  have hD : 0 < D := lt_trans (by positivity : 0 < 1+d*c) hz
  let h := μ n
  have hh : d ≤ h := hl n
  have hp : 0 < h := hd.trans_le hh
  have alg : (h:ℂ)*(1+(d:ℂ)*z) = (d:ℂ)*(1+(h:ℂ)*z) + ((h-d:ℝ):ℂ) := by push_cast; ring
  have tri := norm_add_le ((d:ℂ)*(1+(h:ℂ)*z)) ((h-d:ℝ):ℂ)
  rw [← alg,norm_mul,norm_mul] at tri
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,abs_of_pos hd,
    abs_of_nonneg (sub_nonneg.mpr hh)] at tri
  change 1+h*c ≤ (1+d*c)/D * ‖1+(h:ℂ)*z‖
  rw [div_mul_eq_mul_div, le_div_iff₀ hD]
  apply le_of_mul_le_mul_left (a := d) _ hd
  have hgap := mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hz.le)
  have htri := mul_le_mul_of_nonneg_left tri (show 0 ≤ 1+d*c by positivity)
  dsimp [D] at *
  nlinarith

theorem domain_convergence {μ : ℕ → ℝ} {d H c M : ℝ} {z : ℂ} {f : ℕ → ℂ}
    (hd : 0 < d) (hl : ∀ n, d ≤ μ n) (hu : ∀ n, μ n ≤ H)
    (hc : 0 ≤ c) (hM : 0 ≤ M) (hz : 1+d*c < ‖1+(d:ℂ)*z‖)
    (hf : ∀ n, ‖f n‖ ≤ M * growth μ c n) : Summable (fun n => ‖term μ z f n‖) := by
  let D := ‖1+(d:ℂ)*z‖
  have hD : 0 < D := lt_trans (by positivity : 0 < 1+d*c) hz
  apply absolute_convergence (fun n => hd.trans_le (hl n)) hu hc hM
    (q := (1+d*c)/D) (by positivity) ((div_lt_one hD).2 hz) (hilger_separation hd hl hc hz) hf

end
end LaplaceRevisited
