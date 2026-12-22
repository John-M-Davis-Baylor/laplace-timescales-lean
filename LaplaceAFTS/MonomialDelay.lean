import LaplaceAFTS.RationalDelay
import TimeScales.TaylorMonomials

/-! The Taylor monomials in Examples 1.1 and 2.1 and their zero-pole residues. -/
namespace LaplaceRevisited.AFTS
noncomputable section

variable {T : TimeScale} {s τ t d : ℝ}

/-- On a forward orbit the zero-pole residue is the Taylor monomial, even
before imposing the graininess bound used to exhaust the time scale. -/
theorem residueSignal_taylorMono (hs : s ∈ T) (k n : ℕ) :
    residueSignal (stepFrom T s) 0 k n = TimeScale.taylorMono T k (T.σ^[n] s) s := by
  have mem (j : ℕ) : T.σ^[j] s ∈ T := by
    induction j with
    | zero => exact hs
    | succ j ih => rw [Function.iterate_succ_apply']; exact T.sigma_mem ih
  induction n generalizing k with
  | zero =>
    cases k <;> simp [residueSignal, expansion, Polynomial.coeff_one, TimeScale.taylorMono_zero_apply]
  | succ n ih =>
    cases k with
    | zero =>
      have prev := ih 0
      rw [residue_zero_order, TimeScale.taylorMono_zero_apply] at prev
      simp [residue_zero_order, exponential, prev, TimeScale.taylorMono_zero_apply]
    | succ k =>
      have jump := TimeScale.taylorMono_succ_sub k (T.sigma_mem (mem n)) (mem n) hs
      rw [T.deltaIntegral_sigma _ (mem n), Complex.real_smul] at jump
      rw [residue_step, ih, ih, Function.iterate_succ_apply']
      simp only [mul_zero, add_zero, mul_one, stepFrom]
      linear_combination -jump

/-- The first AFTS Taylor monomial based at zero is the time coordinate. -/
theorem example_1_1_linear (h₀ : (0 : ℝ) ∈ T) (ht : t ∈ T) :
    TimeScale.taylorMono T 1 t 0 = (t : ℂ) := by
  change T.deltaIntegral (fun _ => (1 : ℂ)) 0 t = _
  simp [T.deltaIntegral_const h₀ ht, Complex.real_smul]

/-- The graininess correction in the displayed quadratic, on arbitrary time scales. -/
theorem example_1_1_quadratic (h₀ : (0 : ℝ) ∈ T) (ht : t ∈ T) (ht₀ : 0 ≤ t) :
    TimeScale.taylorMono T 2 t 0 = (((t^2 - T.deltaIntegral T.μ 0 t) / 2 : ℝ) : ℂ) := by
  have hprod := T.deltaIntegral_mul_deriv_sigma
    (f := fun x : ℝ => x) (g := fun x : ℝ => x)
    (T.isRdContinuous_const (1 : ℝ)) (T.isRdContinuous_const (1 : ℝ))
    (fun x _ => T.hasDeltaDerivAt_id x) (fun x _ => T.hasDeltaDerivAt_id x) h₀ ht
  simp only [mul_one, one_mul, mul_zero, sub_zero] at hprod
  have split := T.deltaIntegral_add T.isRdContinuous_id T.isRdContinuous_mu h₀ ht
  have jump : (fun x => x + T.μ x) = T.σ := by
    funext x
    change x + (T.σ x - x) = _
    ring
  rw [jump] at split
  have value : T.deltaIntegral (fun x : ℝ => x) 0 t = (t^2 - T.deltaIntegral T.μ 0 t) / 2 := by
    linarith only [split, hprod, sq t]
  change T.deltaIntegral (fun x => TimeScale.taylorMono T 1 x 0) 0 t = _
  rw [T.deltaIntegral_congr_on (fun x hx => example_1_1_linear h₀ hx) 0 t, ← value,
    T.deltaIntegral_of_le _ ht₀, T.deltaIntegral_of_le _ ht₀]
  exact Complex.ofRealCLM.integral_comp_comm (T.isRdContinuous_id.integrableOn_Ico h₀ ht)

/-- The paper's single-pole inverse equals the AFTS Taylor monomial at every
nonnegative point on a uniformly separated scale. -/
theorem example_1_1_inverse (h₀ : (0 : ℝ) ∈ T) (ht : t ∈ T) (ht₀ : 0 ≤ t)
    (hd : 0 < d) (hl : ∀ u ∈ T, d ≤ T.μ u) (k : ℕ) :
    partialFractionInverse T {()} (fun _ => 0) (fun _ => 1) (fun _ => k) t =
      TimeScale.taylorMono T k t 0 := by
  obtain ⟨n, rfl⟩ := exists_node_eq h₀ hd hl ht ht₀
  have orbit (j : ℕ) : T.σ^[j] 0 = node T j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih]; rfl
  have steps : stepFrom T 0 = step T := funext fun j => congrArg T.μ (orbit j)
  rw [partialFractionInverse_node _ _ _ _ _ h₀ hd hl]
  simpa [orbit, steps] using residueSignal_taylorMono h₀ k n

/-- The AFTS transform of every monomial in Example 1.1 on a common
sufficient exterior. In particular k=2 gives 1/z³ for the quadratic. -/
theorem example_1_1_transform (h₀ : (0 : ℝ) ∈ T) (hd : 0 < d) (hl : ∀ u ∈ T, d ≤ T.μ u)
    {H : ℝ} (hu : ∀ u ∈ T, T.μ u ≤ H) (k : ℕ) {z : ℂ} (hz : 1+d < ‖1+(d:ℂ)*z‖) :
    laplaceIntegral T (fun t => TimeScale.taylorMono T k t 0) z = 1/z^(k+1) := by
  have reg := regressive_of_domain T hd hl (c := 1) zero_le_one (by simpa using hz)
  have ext : 1+d*(‖(0:ℂ)‖+1) < ‖1+(d:ℂ)*z‖ := by simpa using hz
  have hn := ne_pole_of_exterior hd (le_refl (‖(0:ℂ)‖+1)) ext
  have h := repeated_pole_transform hd (fun n => hl _ (node_mem T h₀ n))
    (fun n => hu _ (node_mem T h₀ n)) ext hn
    (fun n => by simpa only [step, Complex.real_smul] using reg.one_add_mu_smul_ne_zero (node_mem T h₀ n)) k
  have mono : Monotone (node T) := monotone_nat_of_le_succ fun j => T.le_sigma _
  have eqn : (fun t => TimeScale.taylorMono T k t 0) ∘ node T = residueSignal (step T) 0 k := by
    funext n
    have he := example_1_1_inverse h₀ (node_mem T h₀ n) (mono (Nat.zero_le n)) hd hl k
    rw [partialFractionInverse_node _ _ _ _ _ h₀ hd hl] at he
    simpa using he.symm
  rw [← eqn] at h
  have bridge := integral_of_summable_terms T h₀ _ hd hl reg h.summable.norm
  simpa [laplaceIntegral, one_div] using bridge.2.1.symm.trans h.tsum_eq

/-- The parameter k selects the pole of order k+1 with coefficient one at zero. -/
abbrev delayedMonomial (T : TimeScale) (s : ℝ) (k : ℕ) :=
  delayedPartialFraction T s {()} (fun _ => 0) (fun _ => 1) (fun _ => k)

/-- Example 2.1 on every time-scale point, including the activation point. -/
theorem example_2_1_monomial (hτ : τ ∈ T) (ht : t ∈ T) (hd : 0 < d)
    (hl : ∀ u ∈ T, d ≤ T.μ u) (k : ℕ) :
    delayedMonomial T (T.σ τ) k t =
      if T.σ τ ≤ t then TimeScale.taylorMono T k t (T.σ τ) else 0 := by
  split_ifs with h
  · obtain ⟨n,rfl⟩ := reaches_from (T.sigma_mem hτ) ht h hd hl
    simp [delayedMonomial, delayedPartialFraction_sample _ _ _ _ (T.sigma_mem hτ) hd hl,
      residueSignal_taylorMono (T.sigma_mem hτ)]
  · exact delayedPartialFraction_before _ _ _ _ (lt_of_not_ge h)

end
end LaplaceRevisited.AFTS

