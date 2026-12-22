import LaplaceAFTS.Values
import LaplaceRevisited.Inversion

/-! Inversion of a supplied finite partial-fraction expansion on an AFTS
scale with bounded positive graininess. -/

namespace LaplaceRevisited.AFTS
open Set
noncomputable section

/-- The polynomial used to take residues agrees with the AFTS exponential
at every regressive parameter. It also supplies the continuation at other parameters. -/
theorem expansion_eval_deltaExp (T : TimeScale) (h₀ : (0 : ℝ) ∈ T) (a w : ℂ)
    (hr : T.IsRegressive (fun _ => a+w)) (n : ℕ) :
    (expansion (step T) a n).eval w = T.deltaExp (fun _ => a+w) (node T n) 0 := by
  rw [expansion_eval]
  induction n with
  | zero => simp [exponential, node]
  | succ n ih =>
    rw [exponential, node, T.deltaExp_sigma hr (node_mem _ h₀ n) h₀, ih]
    simp only [step, Complex.real_smul]
    ring

/-- The inverse signal at the forward jumps is the sum of the Laurent coefficients.
Extend by zero off those samples to give the AFTS integral a real-domain integrand. -/
def partialFractionInverse {ι : Type*} (T : TimeScale) (S : Finset ι)
    (a b : ι → ℂ) (k : ι → ℕ) : ℝ → ℂ :=
  Function.extend (node T) (fun n => ∑ i ∈ S, b i * residueSignal (step T) (a i) (k i) n)
    (fun _ => 0)

theorem partialFractionInverse_node {ι : Type*} (T : TimeScale) (S : Finset ι)
    (a b : ι → ℂ) (k : ι → ℕ) (h₀ : (0 : ℝ) ∈ T) {d : ℝ} (hd : 0 < d)
    (hl : ∀ t ∈ T, d ≤ T.μ t) (n : ℕ) :
    partialFractionInverse T S a b k (node T n) =
      ∑ i ∈ S, b i * residueSignal (step T) (a i) (k i) n := by
  have hs : StrictMono (node T) := strictMono_nat_of_lt_succ fun j =>
    sub_pos.mp (hd.trans_le (hl _ (node_mem _ h₀ j)))
  exact hs.injective.extend_apply _ _ n

/-- A uniform bound for the residue sum on any nonnegative grid. -/
theorem partialFraction_bound {ι : Type*} (S : Finset ι) (a b : ι → ℂ) (k : ι → ℕ)
    {μ : ℕ → ℝ} (nonneg : ∀ n, 0 ≤ μ n) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ i ∈ S, ‖a i‖+1 ≤ c) (n : ℕ) :
    ‖∑ i ∈ S, b i * residueSignal μ (a i) (k i) n‖ ≤ (∑ i ∈ S, ‖b i‖) * growth μ c n := by
  have hg {v : ℝ} (hv : 0 ≤ v) (hvc : v ≤ c) (n : ℕ) :
      growth μ v n ≤ growth μ c n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [growth]
      exact mul_le_mul ih (add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left hvc (nonneg n)))
        (by have := nonneg n; positivity)
        (growth_nonneg nonneg hc n)
  rw [Finset.sum_mul]
  apply (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((residue_growth _ _ nonneg _ _).trans
    (hg (by positivity) (ha i hi) n)) (norm_nonneg _)

theorem ne_pole_of_exterior {a z : ℂ} {d c : ℝ} (hd : 0 < d) (ha : ‖a‖+1 ≤ c)
    (hz : 1+d*c < ‖1+(d:ℂ)*z‖) : z ≠ a := by
  rintro rfl
  have h := norm_add_le (1 : ℂ) ((d : ℂ)*z)
  rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le] at h
  nlinarith [mul_le_mul_of_nonneg_left ha hd.le]

/-- Finite rational inversion for the AFTS delta integral. Include every partial
fraction, even at a nonregressive pole. The common exterior below is sufficient. -/
theorem theorem_1_4_rational {ι : Type*} (T : TimeScale) (S : Finset ι)
    (a b : ι → ℂ) (k : ι → ℕ) (h₀ : (0 : ℝ) ∈ T) {d H c : ℝ} (hd : 0 < d)
    (hl : ∀ t ∈ T, d ≤ T.μ t) (hu : ∀ t ∈ T, T.μ t ≤ H) (hc : 0 ≤ c)
    (ha : ∀ i ∈ S, ‖a i‖+1 ≤ c) {z : ℂ} (hz : 1+d*c < ‖1+(d:ℂ)*z‖) :
    laplaceIntegral T (partialFractionInverse T S a b k) z =
      ∑ i ∈ S, b i * (z-a i)⁻¹^(k i+1) := by
  have samples := partialFractionInverse_node T S a b k h₀ hd hl
  have data : TypeIIData T (partialFractionInverse T S a b k) d H c (∑ i ∈ S, ‖b i‖) := by
    apply data_of_sample_bound h₀ hd hl hu hc (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    intro n
    rw [samples]
    exact partialFraction_bound S a b k (fun j => T.mu_nonneg _) hc ha n
  have reg := regressive_of_domain T hd hl hc hz
  rw [laplaceIntegral_eq_transform data hz, show partialFractionInverse T S a b k ∘ node T =
    (fun n => ∑ i ∈ S, b i * residueSignal (step T) (a i) (k i) n) from funext samples]
  exact (rational_inversion S a b k hd (fun n => hl _ (node_mem _ h₀ n))
    (fun n => hu _ (node_mem _ h₀ n))
    (fun i hi => lt_of_le_of_lt (by gcongr; exact ha i hi) hz)
    (fun i hi => ne_pole_of_exterior hd (ha i hi) hz)
    (fun n => by simpa only [Complex.real_smul, step] using
      reg.one_add_mu_smul_ne_zero (node_mem T h₀ n))).tsum_eq

end
end LaplaceRevisited.AFTS
