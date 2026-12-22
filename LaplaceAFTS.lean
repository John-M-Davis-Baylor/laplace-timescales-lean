import LaplaceRevisited.Domain
import TimeScales.Exponential
import Mathlib.Order.SuccPred.IntervalSucc

/-! Theorem 1.1 of Davis et al. on an AFTS time scale with bounded positive
graininess. The sample at index zero is the integration origin. -/

namespace LaplaceRevisited.AFTS
open Set MeasureTheory Filter
open scoped Topology
noncomputable section

/-- The successive AFTS forward jumps from zero. -/
def node (T : TimeScale) : ℕ → ℝ
  | 0 => 0
  | n + 1 => T.σ (node T n)

abbrev step (T : TimeScale) (n : ℕ) : ℝ := T.μ (node T n)

theorem node_mem (T : TimeScale) (h₀ : (0 : ℝ) ∈ T) (n : ℕ) : node T n ∈ T := by
  induction n with
  | zero => exact h₀
  | succ n ih => exact T.sigma_mem ih

/-- The integrand in (1.1), including the forward jump on the exponential. -/
def integrand (T : TimeScale) (z : ℂ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  f t * T.deltaExp (T.circleMinus (fun _ => z)) (T.σ t) 0

theorem kernel_eq_deltaExp (T : TimeScale) (h₀ : (0 : ℝ) ∈ T) {z : ℂ}
    (hz : T.IsRegressive (fun _ => z)) (n : ℕ) :
    kernel (step T) z n = T.deltaExp (T.circleMinus (fun _ => z)) (node T n) 0 := by
  rw [T.deltaExp_circleMinus hz (node_mem T h₀ n) h₀]
  induction n with
  | zero => simp [node, kernel]
  | succ n ih =>
    rw [kernel, ih, node, T.deltaExp_sigma hz (node_mem T h₀ n) h₀]
    simp [step, Complex.real_smul, div_eq_mul_inv, mul_comm]

theorem growth_eq_deltaExpReal (T : TimeScale) (h₀ : (0 : ℝ) ∈ T) {c : ℝ} (hc : 0 ≤ c)
    (n : ℕ) : growth (step T) c n = T.deltaExpReal (fun _ => c) (node T n) 0 := by
  have hreg : T.IsRegressive (fun _ : ℝ => c) :=
    ⟨T.isRdContinuous_const c, fun t _ => by
      change 1 + T.μ t * c ≠ 0
      exact (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (T.mu_nonneg t) hc)).ne'⟩
  have cast_eq : (growth (step T) c n : ℂ) = T.deltaExp (fun _ => (c : ℂ)) (node T n) 0 := by
    induction n with
    | zero => simp [node, growth]
    | succ n ih =>
      rw [growth, node, T.deltaExp_sigma (T.isRegressive_ofReal hreg) (node_mem T h₀ n) h₀]
      push_cast
      rw [ih]
      simp [step, Complex.real_smul, mul_comm]
  simpa [TimeScale.deltaExpReal] using congrArg Complex.re cast_eq

/-- Each existing Laplace summand is exactly one AFTS delta integral. -/
theorem term_eq_deltaIntegral (T : TimeScale) (h₀ : (0 : ℝ) ∈ T) {z : ℂ}
    (hz : T.IsRegressive (fun _ => z)) (f : ℝ → ℂ) (n : ℕ) :
    term (step T) z (f ∘ node T) n =
      T.deltaIntegral (integrand T z f) (node T n) (node T (n+1)) := by
  rw [node, T.deltaIntegral_sigma _ (node_mem T h₀ n)]
  simp only [term, integrand, kernel_eq_deltaExp T h₀ hz, node, Function.comp_apply,
    Complex.real_smul, step, mul_assoc]

theorem regressive_of_domain (T : TimeScale) {d c : ℝ} {z : ℂ}
    (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t) (hc : 0 ≤ c)
    (hz : 1 + d*c < ‖1 + (d : ℂ)*z‖) : T.IsRegressive (fun _ => z) := by
  refine ⟨T.isRdContinuous_const z, fun t ht => ?_⟩
  change 1 + (T.μ t : ℂ) * z ≠ 0
  intro he
  have h := hilger_separation (μ := fun _ => T.μ t) hd (fun _ => hl t (T.kappa_subset ht)) hc hz 0
  change 1 + T.μ t * c ≤ _ * ‖1 + (T.μ t : ℂ) * z‖ at h
  rw [he, norm_zero, mul_zero] at h
  linarith [mul_nonneg (T.mu_nonneg t) hc]

theorem cells_cover (T : TimeScale) {d : ℝ} (hd : 0 < d) (hl : ∀ n, d ≤ step T n) :
    (⋃ n, Ico (node T n) (node T (n+1))) = Ici 0 := by
  have lower (n : ℕ) : (n : ℝ)*d ≤ node T n := by
    induction n with
    | zero => simp [node]
    | succ n ih =>
      have h := hl n
      change d ≤ T.σ (node T n) - node T n at h
      rw [Nat.cast_succ, node]
      linarith
  apply iUnion_Ico_map_succ_eq_Ici (f := node T)
  · intro n
    exact le_trans (by change 0 ≤ (n : ℝ)*d; positivity) (lower n)
  · rintro ⟨b, hb⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (b/d)
    exact (not_lt_of_ge ((lower n).trans (hb (mem_range_self n)))) ((div_lt_iff₀ hd).mp hn)

private theorem integrableOn_cell (T : TimeScale) (g : ℝ → ℂ) {t : ℝ} (ht : t ∈ T) :
    IntegrableOn g (Ico t (T.σ t)) T.deltaMeasure := by
  rcases T.sigma_eq_self_or_isRightScattered ht with he | hrs
  · simp [he]
  · rw [IntegrableOn, T.deltaMeasure_restrict_Ico_sigma hrs]
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Truncating at node N includes precisely the first N terms. -/
theorem partialSum_eq_deltaIntegral (T : TimeScale) (h₀ : (0 : ℝ) ∈ T) {z : ℂ}
    (hz : T.IsRegressive (fun _ => z)) (f : ℝ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range N, term (step T) z (f ∘ node T) n =
      T.deltaIntegral (integrand T z f) 0 (node T N) := by
  have mono : Monotone (node T) := monotone_nat_of_le_succ fun n => T.le_sigma (node T n)
  have hnonneg (n : ℕ) : 0 ≤ node T n := mono (Nat.zero_le n)
  have intPrefix (n : ℕ) : IntegrableOn (integrand T z f) (Ico 0 (node T n)) T.deltaMeasure := by
    induction n with
    | zero => simp [node]
    | succ n ih =>
      change IntegrableOn _ (Ico 0 (T.σ (node T n))) _
      rw [← Ico_union_Ico_eq_Ico (hnonneg n) (T.le_sigma _)]
      exact ih.union (integrableOn_cell T _ (node_mem T h₀ n))
  induction N with
  | zero => simp [node, T.deltaIntegral_self]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, term_eq_deltaIntegral T h₀ hz,
      show node T (n+1) = T.σ (node T n) from rfl,
      T.deltaIntegral_of_le _ (hnonneg n), T.deltaIntegral_of_le _ (T.le_sigma (node T n)),
      T.deltaIntegral_of_le _ ((hnonneg n).trans (T.le_sigma _)),
      ← Ico_union_Ico_eq_Ico (hnonneg n) (T.le_sigma _)]
    exact (setIntegral_union Ico_disjoint_Ico_same measurableSet_Ico
      (intPrefix n) (integrableOn_cell T _ (node_mem T h₀ n))).symm

/-- Absolute summability of the sampled integrand suffices for the delta integral. -/
theorem integral_of_summable_terms (T : TimeScale) (h₀ : (0 : ℝ) ∈ T) (f : ℝ → ℂ)
    {d : ℝ} {z : ℂ} (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t)
    (reg : T.IsRegressive (fun _ => z))
    (absSum : Summable fun n => ‖term (step T) z (f ∘ node T) n‖) :
    IntegrableOn (integrand T z f) (Ici 0) T.deltaMeasure ∧
    transform (step T) z (f ∘ node T) = (∫ t in Ici 0, integrand T z f t ∂T.deltaMeasure) ∧
    Tendsto (fun N => T.deltaIntegral (integrand T z f) 0 (node T N)) atTop
      (𝓝 (transform (step T) z (f ∘ node T))) := by
  let cell (n : ℕ) := Ico (node T n) (node T (n+1))
  have hn := node_mem T h₀
  have mono : Monotone (node T) := monotone_nat_of_le_succ fun n => T.le_sigma (node T n)
  have cover : (⋃ n, cell n) = Ici 0 := cells_cover T hd fun n => hl _ (hn n)
  have disj : Pairwise (Function.onFun Disjoint cell) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (not_lt_of_ge ((mono h).trans hj.1)) hi.2
    · exact (not_lt_of_ge ((mono h).trans hi.1)) hj.2
  have eqTerm (n : ℕ) : term (step T) z (f ∘ node T) n =
      ∫ t in cell n, integrand T z f t ∂T.deltaMeasure :=
    (term_eq_deltaIntegral T h₀ reg f n).trans (T.deltaIntegral_of_le _ (T.le_sigma _))
  have hi : IntegrableOn (integrand T z f) (⋃ n, cell n) T.deltaMeasure := by
    apply integrableOn_iUnion_of_summable_integral_norm
    · exact fun n => integrableOn_cell T _ (hn n)
    · apply absSum.congr
      intro n
      rw [term_eq_deltaIntegral T h₀ reg f]
      change ‖T.deltaIntegral _ _ (T.σ (node T n))‖ =
        ∫ t in Ico (node T n) (T.σ (node T n)), ‖integrand T z f t‖ ∂T.deltaMeasure
      rw [← T.deltaIntegral_of_le _ (T.le_sigma (node T n))]
      rw [T.deltaIntegral_sigma _ (hn n), T.deltaIntegral_sigma _ (hn n), norm_smul,
        Real.norm_of_nonneg (T.mu_nonneg _), smul_eq_mul]
  have hi₀ : IntegrableOn (integrand T z f) (Ici 0) T.deltaMeasure := cover ▸ hi
  refine ⟨hi₀, ?_, ?_⟩
  · have sum := hasSum_integral_iUnion (fun n => (measurableSet_Ico : MeasurableSet (cell n))) disj hi
    rw [← cover, ← sum.tsum_eq]
    exact tsum_congr eqTerm
  · simp_rw [← partialSum_eq_deltaIntegral T h₀ reg f, transform]
    exact absSum.of_norm.hasSum.tendsto_sum_nat

/-- Theorem 1.1, including absolute delta-integrability and the value of the
integral in terms of the repository's transform. The growth hypothesis uses
the AFTS real exponential. -/
theorem theorem_1_1 (T : TimeScale) (h₀ : (0 : ℝ) ∈ T) (f : ℝ → ℂ)
    {d H c M : ℝ} {z : ℂ} (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t)
    (hu : ∀ t ∈ T, T.μ t ≤ H) (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hz : 1 + d*c < ‖1 + (d : ℂ)*z‖)
    (hf : ∀ t ∈ T, 0 ≤ t → ‖f t‖ ≤ M * T.deltaExpReal (fun _ => c) t 0) :
    IntegrableOn (integrand T z f) (Ici 0) T.deltaMeasure ∧
    transform (step T) z (f ∘ node T) = (∫ t in Ici 0, integrand T z f t ∂T.deltaMeasure) ∧
    Tendsto (fun N => T.deltaIntegral (integrand T z f) 0 (node T N)) atTop
      (𝓝 (transform (step T) z (f ∘ node T))) := by
  apply integral_of_summable_terms T h₀ f hd hl (regressive_of_domain T hd hl hc hz)
  have mono : Monotone (node T) := monotone_nat_of_le_succ fun n => T.le_sigma _
  exact domain_convergence hd (fun n => hl _ (node_mem T h₀ n)) (fun n => hu _ (node_mem T h₀ n)) hc hM hz
    (f := f ∘ node T) (fun n => by
      rw [growth_eq_deltaExpReal T h₀ hc]
      exact hf _ (node_mem T h₀ n) (mono (Nat.zero_le n)))

end
end LaplaceRevisited.AFTS
