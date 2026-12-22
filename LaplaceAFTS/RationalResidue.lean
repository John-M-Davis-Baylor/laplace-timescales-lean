import LaplaceAFTS.ConvolutionLaws
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Theorem 1.4 as stated in the paper. F = P/Q is any strictly proper rational
function with regressive poles, and the inverse is the sum of the complex residues
of e_z(t,s) F(z). A residue is the limit of integrals over shrinking circles.
Definition 2.1, Theorem 2.1 and the convolution laws are stated in the same form. -/

namespace LaplaceRevisited.AFTS
open Set Filter Topology Polynomial Bornology MeasureTheory
noncomputable section

variable {T : TimeScale} {s t τ d H c : ℝ} {z : ℂ} {P Q : ℂ[X]}

/-- The residue of f at w: the limit of (2πi)⁻¹ ∮ f over circles shrinking to w. -/
def residue (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun r => (2*Real.pi*Complex.I)⁻¹ * ∮ ζ in C(w, r), f ζ

/-- Eventually constant circle integrals determine the residue. -/
theorem residue_eq {f : ℂ → ℂ} {w A : ℂ}
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∮ ζ in C(w, r), f ζ = 2*Real.pi*Complex.I*A) :
    residue f w = A := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [h] with r hr
  rw [hr, inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero]

/-- Partial fractions for a strictly proper rational function over `ℂ`. -/
private theorem exists_partialFraction {P Q : ℂ[X]} (hPQ : P.degree < Q.degree) :
    ∃ A : ℂ → ℕ → ℂ, ∀ ζ ∉ Q.roots.toFinset, P.eval ζ / Q.eval ζ =
      ∑ p ∈ Q.roots.toFinset, ∑ j ∈ Finset.range (Q.rootMultiplicity p),
        A p j / (ζ - p) ^ (j + 1) := by
  classical
  have hQ : Q ≠ 0 := fun h ↦ by simp [h] at hPQ
  set S := Q.roots.toFinset with hS
  set n : ℂ → ℕ := fun p ↦ Q.rootMultiplicity p with hn
  have hlead : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hQ
  set M : ℂ[X] := ∏ p ∈ S, (X - C p) ^ n p with hM
  have hQM : Q = C Q.leadingCoeff * M := by
    have h1 := (IsAlgClosed.splits Q).eq_prod_roots
    rw [Finset.prod_multiset_map_count] at h1
    simpa only [hM, hS, hn, count_roots] using h1
  have hMm : M.Monic := monic_prod_of_monic _ _ fun p _ ↦ (monic_X_sub_C p).pow _
  have hdeg : M.degree = Q.degree := by
    conv_rhs => rw [hQM, degree_C_mul hlead]
  have hcop : Set.Pairwise (S : Set ℂ) fun i j ↦ IsCoprime (X - C i : ℂ[X]) (X - C j) :=
    fun i _ j _ hij ↦ isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hij).isUnit
  obtain ⟨q, r, hr, hf⟩ := eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow (C Q.leadingCoeff⁻¹ * P)
    (fun p _ ↦ monic_X_sub_C p) hcop n
  -- the polynomial part vanishes
  have hsum : (∑ i ∈ S, ∑ j, r i j * (X - C i) ^ j.1 * ∏ k ∈ S.erase i, (X - C k) ^ n k).degree <
      M.degree := by
    have hM0 : M.degree = ((∑ p ∈ S, n p : ℕ) : WithBot ℕ) := by
      rw [hM, degree_prod]
      push_cast
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [degree_pow, degree_X_sub_C, nsmul_one]
    have hbot : (⊥ : WithBot ℕ) < M.degree := bot_lt_iff_ne_bot.2 (degree_ne_bot.2 hMm.ne_zero)
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff hbot).2 fun i hi ↦ ?_)
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff hbot).2 fun j _ ↦ ?_)
    have h1 : (r i j).degree ≤ 0 := by
      have := hr i hi j
      rw [degree_X_sub_C] at this
      exact Nat.WithBot.lt_one_iff_le_zero.1 this
    rw [degree_mul, degree_mul, degree_pow, degree_X_sub_C, degree_prod, hM0]
    have h2 : ∑ k ∈ S.erase i, ((X - C k : ℂ[X]) ^ n k).degree =
        ((∑ k ∈ S.erase i, n k : ℕ) : WithBot ℕ) := by
      push_cast
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [degree_pow, degree_X_sub_C, nsmul_one]
    rw [h2, nsmul_one, ← Finset.add_sum_erase S n hi]
    calc (r i j).degree + ((j.1 : ℕ) : WithBot ℕ) + ((∑ k ∈ S.erase i, n k : ℕ) : WithBot ℕ)
        ≤ 0 + ((j.1 : ℕ) : WithBot ℕ) + ((∑ k ∈ S.erase i, n k : ℕ) : WithBot ℕ) := by gcongr
      _ = ((j.1 + ∑ k ∈ S.erase i, n k : ℕ) : WithBot ℕ) := by push_cast; rw [zero_add]
      _ < ((n i + ∑ k ∈ S.erase i, n k : ℕ) : WithBot ℕ) := by
          exact_mod_cast Nat.add_lt_add_right j.2 _
  have hq : q = 0 := by
    by_contra hq0
    have h1 : (q * M).degree < M.degree := by
      have h2 : q * M = C Q.leadingCoeff⁻¹ * P -
          ∑ i ∈ S, ∑ j, r i j * (X - C i) ^ j.1 * ∏ k ∈ S.erase i, (X - C k) ^ n k := by
        rw [hf]; ring
      rw [h2]
      refine (degree_sub_le _ _).trans_lt (max_lt ?_ hsum)
      rw [degree_C_mul (inv_ne_zero hlead), hdeg]
      exact hPQ
    rw [degree_mul] at h1
    have h3 : (0 : WithBot ℕ) ≤ q.degree := zero_le_degree_iff.2 hq0
    exact absurd h1 (not_lt.2 (le_add_of_nonneg_left h3))
  refine ⟨fun p j ↦ if h : j < n p then (r p (Fin.rev ⟨j, h⟩)).coeff 0 else 0, fun ζ hζ ↦ ?_⟩
  have hne : ∀ p ∈ S, ζ - p ≠ 0 := fun p hp ↦ sub_ne_zero.2 fun h ↦ hζ (h ▸ hp)
  have hMe : M.eval ζ = ∏ p ∈ S, (ζ - p) ^ n p := by
    rw [hM, eval_prod]; simp
  have hM0 : M.eval ζ ≠ 0 := by
    rw [hMe]
    exact Finset.prod_ne_zero_iff.2 fun p hp ↦ pow_ne_zero _ (hne p hp)
  have hrc : ∀ i ∈ S, ∀ j, (r i j).eval ζ = (r i j).coeff 0 := by
    intro i hi j
    have h1 : (r i j).degree ≤ 0 := by
      have := hr i hi j
      rw [degree_X_sub_C] at this
      exact Nat.WithBot.lt_one_iff_le_zero.1 this
    rw [eq_C_of_degree_le_zero h1]
    simp
  have h1 := congrArg (eval ζ) hf
  rw [hq, zero_mul, zero_add, eval_mul, eval_C, eval_finsetSum] at h1
  have h2 : P.eval ζ / Q.eval ζ = Q.leadingCoeff⁻¹ * P.eval ζ / M.eval ζ := by
    conv_lhs => rw [hQM, eval_mul, eval_C]
    field_simp
  rw [h2, h1, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [eval_finsetSum, Finset.sum_div, Finset.sum_range, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h3 : M.eval ζ = (ζ - i) ^ n i * ∏ k ∈ S.erase i, (ζ - k) ^ n k := by
    rw [hMe, Finset.mul_prod_erase S (fun k ↦ (ζ - k) ^ n k) hi]
  have h4 : ∏ k ∈ S.erase i, (ζ - k) ^ n k ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun p hp ↦ pow_ne_zero _ (hne p (Finset.mem_of_mem_erase hp))
  have h5 := hne i hi
  have h6 : (ζ - i) ^ n i = (ζ - i) ^ (n i - (j.1 + 1)) * (ζ - i) ^ (j.1 + 1) := by
    rw [← pow_add, Nat.sub_add_cancel j.2]
  simp only [Fin.revPerm_apply, j.2, dite_true]
  rw [eval_mul, eval_mul, hrc i hi, eval_pow, eval_prod, h3, h6, Fin.val_rev]
  simp only [eval_pow, eval_sub, eval_X, eval_C]
  field_simp

/-- A strictly proper rational function has a finite partial-fraction table
whose poles are roots of the denominator. -/
theorem exists_expansion (hPQ : P.degree < Q.degree) :
    ∃ E : FractionExpansion, (∀ i ∈ E.support, i.1 ∈ Q.roots.toFinset) ∧
      ∀ ζ ∉ Q.roots.toFinset, P.eval ζ / Q.eval ζ = E.value ζ := by
  classical
  obtain ⟨A, hA⟩ := exists_partialFraction hPQ
  refine ⟨∑ p ∈ Q.roots.toFinset, ∑ j ∈ Finset.range (Q.rootMultiplicity p),
    Finsupp.single (p,j) (A p j), fun i hi => ?_, fun ζ hζ => ?_⟩
  · obtain ⟨p, hp, h⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hi)
    obtain ⟨j, -, h⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h)
    have := Finset.mem_singleton.mp (Finsupp.support_single_subset h)
    exact this ▸ hp
  · rw [hA ζ hζ]
    simp [map_sum, FractionExpansion.value, div_eq_mul_inv]

/-- One Laurent term on any circle that encloses its pole. -/
private theorem circle_pole (μ : ℕ → ℝ) (n : ℕ) {p w : ℂ} (j : ℕ) {R : ℝ}
    (hp : p ∈ Metric.ball w R) :
    ∮ ζ in C(w, R), exponential μ ζ n * (ζ-p)⁻¹^(j+1) =
      2*Real.pi*Complex.I*residueSignal μ p j n := by
  have hR := Metric.pos_of_mem_ball hp
  have ne (ζ : ℂ) (hζ : ζ ∈ Metric.sphere w R) : ζ-p ≠ 0 := by
    refine sub_ne_zero.mpr ?_
    rintro rfl
    exact (Metric.mem_ball.mp hp).ne (Metric.mem_sphere.mp hζ)
  let N := (expansion μ p n).natDegree + 1 + j
  have expand (ζ : ℂ) (hζ : ζ ∈ Metric.sphere w R) :
      exponential μ ζ n * (ζ-p)⁻¹^(j+1) =
        ∑ m ∈ Finset.range (N+1), residueSignal μ p m n * (ζ-p)^((m:ℤ)-(j+1)) := by
    have e := expansion_eval μ p (ζ-p) n
    rw [add_sub_cancel, eval_eq_sum_range' (n := N+1) (by omega)] at e
    rw [← e, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [zpow_sub₀ (ne ζ hζ), zpow_natCast, residueSignal, mul_assoc, inv_pow, div_eq_mul_inv]
    norm_cast
  rw [circleIntegral.integral_congr hR.le expand, circleIntegral.integral_fun_sum]
  · simp only [circleIntegral.integral_const_mul]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
    · rw [show (j:ℤ)-(j+1) = -1 by ring]
      simp only [zpow_neg_one]
      rw [circleIntegral.integral_sub_inv_of_mem_ball hp, mul_comm]
    · intro m _ hm
      rw [circleIntegral.integral_sub_zpow_of_ne (by omega), mul_zero]
  · intro m _
    refine ContinuousOn.circleIntegrable hR.le (continuousOn_const.mul ?_)
    exact ContinuousOn.zpow₀ (by fun_prop) _ fun ζ hζ => Or.inl (ne ζ hζ)

private theorem exponential_differentiable (μ : ℕ → ℝ) (n : ℕ) :
    Differentiable ℂ fun ζ => exponential μ ζ n := by
  have e : (fun ζ => exponential μ ζ n) = fun ζ => (expansion μ 0 n).eval ζ := by
    funext ζ; rw [expansion_eval, zero_add]
  rw [e]; exact (expansion μ 0 n).differentiable

/-- A circle picks up exactly the Laurent terms whose poles it encloses. -/
private theorem circle_expansion (μ : ℕ → ℝ) (n : ℕ) (E : FractionExpansion) {w : ℂ} {R : ℝ}
    (hR : 0 < R) (off : ∀ i ∈ E.support, dist i.1 w ≠ R) :
    ∮ ζ in C(w, R), exponential μ ζ n * E.value ζ = 2*Real.pi*Complex.I*
      ∑ i ∈ E.support with dist i.1 w < R, E i * residueSignal μ i.1 i.2 n := by
  have ne (i) (hi : i ∈ E.support) (ζ : ℂ) (hζ : ζ ∈ Metric.sphere w R) : ζ-i.1 ≠ 0 := by
    refine sub_ne_zero.mpr ?_
    rintro rfl
    exact off i hi hζ
  have expand (ζ : ℂ) : exponential μ ζ n * E.value ζ =
      ∑ i ∈ E.support, E i * (exponential μ ζ n * (ζ-i.1)⁻¹^(i.2+1)) := by
    rw [FractionExpansion.value_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [expand]
  rw [circleIntegral.integral_fun_sum]
  · rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [circleIntegral.integral_const_mul]
    split_ifs with h
    · rw [circle_pole μ n i.2 (Metric.mem_ball.mpr h)]; ring
    · have hd : DifferentiableOn ℂ (fun ζ => exponential μ ζ n * (ζ-i.1)⁻¹^(i.2+1))
          (Metric.closedBall w R) := by
        refine (exponential_differentiable μ n).differentiableOn.mul
          (DifferentiableOn.pow (DifferentiableOn.inv (by fun_prop) fun ζ hζ => ?_) _)
        refine sub_ne_zero.mpr ?_
        rintro rfl
        exact h (lt_of_le_of_ne hζ (off i hi))
      rw [(hd.mono Metric.closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hR.le]
      simp
  · intro i hi
    refine ContinuousOn.circleIntegrable hR.le (continuousOn_const.mul
      ((exponential_differentiable μ n).continuous.continuousOn.mul
        (ContinuousOn.pow (ContinuousOn.inv₀ (by fun_prop) (ne i hi)) _)))

theorem orbit_mem (hs : s ∈ T) (n : ℕ) : T.σ^[n] s ∈ T := by
  induction n with
  | zero => exact hs
  | succ n ih => rw [Function.iterate_succ_apply']; exact T.sigma_mem ih

private theorem orbit_mono (T : TimeScale) (s : ℝ) : Monotone fun n : ℕ => T.σ^[n] s :=
  monotone_nat_of_le_succ fun j => by rw [Function.iterate_succ_apply']; exact T.le_sigma _

/-- On a scale with graininess bounded below every function is rd-continuous. -/
theorem rd_of_lower (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t) {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E) : T.IsRdContinuous f := .of_continuousOn (discrete_cont hd hl f)

/-- A delta integral depends only on the integrand at the points of T in [a,b). -/
theorem deltaIntegral_congr_points {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℂ}
    (h : ∀ u ∈ T, a ≤ u → u < b → f u = g u) :
    T.deltaIntegral f a b = T.deltaIntegral g a b := by
  rw [T.deltaIntegral_of_le _ hab, T.deltaIntegral_of_le _ hab]
  refine setIntegral_congr_ae measurableSet_Ico ?_
  filter_upwards [T.ae_mem_deltaMeasure] with u hu hI using h u hu hI.1 hI.2

/-- The exponential on a finite stretch is the product of the forward factors.
Only the factors on that stretch must be nonzero. -/
theorem deltaExp_orbit (hs : s ∈ T) (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t) (n : ℕ)
    (hz : ∀ j < n, 1+(stepFrom T s j:ℂ)*z ≠ 0) :
    T.deltaExp (fun _ => z) (T.σ^[n] s) s = exponential (stepFrom T s) z n := by
  classical
  let p : ℝ → ℂ := fun u => if 1+(T.μ u:ℂ)*z = 0 then 0 else z
  have hp : T.IsRegressive p := ⟨rd_of_lower hd hl p, fun u _ => by
    simp only [p, Complex.real_smul]
    split_ifs with h
    · simp
    · exact h⟩
  have same (m : ℕ) (hm : m ≤ n) :
      T.deltaExp p (T.σ^[m] s) s = exponential (stepFrom T s) z m := by
    induction m with
    | zero => simp [exponential]
    | succ m ih =>
      rw [exponential, Function.iterate_succ_apply', T.deltaExp_sigma hp (orbit_mem hs m) hs,
        ih (by omega)]
      have h := hz m (by omega)
      simp only [stepFrom] at h
      simp only [p, h, stepFrom, Complex.real_smul, ite_false]
      ring
  rw [← same n le_rfl, TimeScale.deltaExp, TimeScale.deltaExp]
  congr 1
  refine deltaIntegral_congr_points (orbit_mono T s (Nat.zero_le n)) fun u hu hsu hut => ?_
  obtain ⟨m, rfl⟩ := reaches_from hs hu hsu hd hl
  have hm : m < n := by
    by_contra h
    exact not_lt.mpr (orbit_mono T s (not_lt.mp h)) hut
  have h := hz m hm
  simp only [stepFrom] at h
  simp only [p, h, ite_false]

/-- The paper's x(t,s) = ∑ Res e_z(t,s) F(z), the sum over the poles of F = P/Q. -/
def rationalInverse (T : TimeScale) (P Q : ℂ[X]) (t s : ℝ) : ℂ :=
  ∑ w ∈ Q.roots.toFinset,
    residue (fun ζ => T.deltaExp (fun _ => ζ) t s * (P.eval ζ / Q.eval ζ)) w

/-- On the forward orbit the residues are Taylor coefficients of polynomials. -/
theorem rationalInverse_orbit (hs : s ∈ T) (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t)
    (reg : ∀ w ∈ Q.roots.toFinset, T.IsRegressive fun _ => w) {E : FractionExpansion}
    (hE : ∀ i ∈ E.support, i.1 ∈ Q.roots.toFinset)
    (hF : ∀ ζ ∉ Q.roots.toFinset, P.eval ζ / Q.eval ζ = E.value ζ) (n : ℕ) :
    rationalInverse T P Q (T.σ^[n] s) s =
      ∑ i ∈ E.support, E i * residueSignal (stepFrom T s) i.1 i.2 n := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to hE]
  refine Finset.sum_congr rfl fun w hw => residue_eq ?_
  have far : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ p ∈ Q.roots.toFinset, p ≠ w → r < dist p w := by
    refine (Filter.eventually_all_finset _).2 fun p _ => ?_
    by_cases hp : p = w
    · exact .of_forall fun _ h => absurd hp h
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (dist_pos.2 hp))] with r hr _ using hr
  have near : ∀ᶠ ζ in 𝓝 w, ∀ j ∈ Finset.range n, 1+(stepFrom T s j:ℂ)*ζ ≠ 0 := by
    refine (Filter.eventually_all_finset _).2 fun j _ => ?_
    refine ContinuousAt.eventually_ne (by fun_prop) ?_
    simpa only [stepFrom, Complex.real_smul] using
      (reg w hw).one_add_mu_smul_ne_zero (orbit_mem hs j)
  obtain ⟨ε, hε, small⟩ := Metric.eventually_nhds_iff.mp near
  filter_upwards [far, self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hε)] with r hr h0 hrε
  have h0 : 0 < r := h0
  have onSphere (ζ : ℂ) (hζ : ζ ∈ Metric.sphere w r) :
      T.deltaExp (fun _ => ζ) (T.σ^[n] s) s * (P.eval ζ / Q.eval ζ) =
        exponential (stepFrom T s) ζ n * E.value ζ := by
    have hζ' : dist ζ w = r := hζ
    rw [deltaExp_orbit hs hd hl n fun j hj =>
      small (by rw [hζ']; exact hrε) j (Finset.mem_range.mpr hj), hF ζ fun h => ?_]
    by_cases e : ζ = w
    · rw [e, dist_self] at hζ'; exact h0.ne hζ'
    · exact (hr ζ h e).ne' hζ'
  rw [circleIntegral.integral_congr h0.le onSphere, circle_expansion _ _ _ h0]
  · congr 1
    refine Finset.sum_congr (Finset.filter_congr fun i hi => ?_) fun _ _ => rfl
    refine ⟨fun h => ?_, fun h => by rw [h, dist_self]; exact h0⟩
    by_contra e
    exact (hr _ (hE i hi) e).not_gt h
  · intro i hi h
    by_cases e : i.1 = w
    · rw [e, dist_self] at h; exact h0.ne h
    · exact (hr _ (hE i hi) e).ne' h

private theorem rationalInverse_eq_delayed (hs : s ∈ T) (ht : t ∈ T) (hst : s ≤ t) (hd : 0 < d)
    (hl : ∀ t ∈ T, d ≤ T.μ t) (reg : ∀ w ∈ Q.roots.toFinset, T.IsRegressive fun _ => w)
    {E : FractionExpansion} (hE : ∀ i ∈ E.support, i.1 ∈ Q.roots.toFinset)
    (hF : ∀ ζ ∉ Q.roots.toFinset, P.eval ζ / Q.eval ζ = E.value ζ) :
    rationalInverse T P Q t s = delayedPartialFraction T s E.support Prod.fst E Prod.snd t := by
  obtain ⟨n, rfl⟩ := reaches_from hs ht hst hd hl
  rw [rationalInverse_orbit hs hd hl reg hE hF, delayedPartialFraction_sample _ _ _ _ hs hd hl]

private theorem orbit_zero (T : TimeScale) (n : ℕ) : T.σ^[n] 0 = node T n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

private theorem rationalInverse_eq_signal (h₀ : (0:ℝ) ∈ T) (hd : 0 < d)
    (hl : ∀ t ∈ T, d ≤ T.μ t) (reg : ∀ w ∈ Q.roots.toFinset, T.IsRegressive fun _ => w)
    {E : FractionExpansion} (hE : ∀ i ∈ E.support, i.1 ∈ Q.roots.toFinset)
    (hF : ∀ ζ ∉ Q.roots.toFinset, P.eval ζ / Q.eval ζ = E.value ζ) :
    EqOn (fun t => rationalInverse T P Q t 0) (E.signal T) ((T : Set ℝ) ∩ Ici 0) := by
  intro t ht
  obtain ⟨n, rfl⟩ := exists_node_eq h₀ hd hl ht.1 ht.2
  have grid : stepFrom T 0 = step T := funext fun j => congrArg T.μ (orbit_zero T j)
  have h := rationalInverse_orbit h₀ hd hl reg hE hF n
  rw [orbit_zero, grid] at h
  exact h.trans (partialFractionInverse_node T _ _ _ _ h₀ hd hl n).symm

private theorem integrand_congr {f g : ℝ → ℂ} (h : EqOn f g ((T : Set ℝ) ∩ Ici 0)) (z : ℂ) :
    integrand T z f =ᵐ[T.deltaMeasure.restrict (Ici 0)] integrand T z g := by
  filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure,
    ae_restrict_mem (μ := T.deltaMeasure) measurableSet_Ici] with t ht h0
  simp only [integrand, h ⟨ht, h0⟩]

/-- The transform depends only on the signal at nonnegative time-scale points. -/
theorem laplaceIntegral_congr {f g : ℝ → ℂ} (h : EqOn f g ((T : Set ℝ) ∩ Ici 0)) :
    laplaceIntegral T f = laplaceIntegral T g :=
  funext fun z => integral_congr_ae (integrand_congr h z)

theorem convergenceDomain_congr {f g : ℝ → ℂ} (h : EqOn f g ((T : Set ℝ) ∩ Ici 0)) :
    convergenceDomain T f = convergenceDomain T g :=
  Set.ext fun z => and_congr_right fun _ => integrable_congr (integrand_congr h z)

private theorem typeII_congr {f g : ℝ → ℂ} {M : ℝ} (h : EqOn f g ((T : Set ℝ) ∩ Ici 0))
    (hg : TypeIIData T g d H c M) : TypeIIData T f d H c M :=
  { hg with growth_bound := fun t ht h0 => by rw [h ⟨ht, h0⟩]; exact hg.growth_bound t ht h0 }

/-- The half plane Re z > c lies in the region of convergence D. -/
theorem exterior_of_re (hd : 0 < d) (hz : c < z.re) : 1+d*c < ‖1+(d:ℂ)*z‖ := by
  refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
  simp only [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul]
  linarith [mul_lt_mul_of_pos_left hz hd]

private theorem poles_bound {E : FractionExpansion}
    (ha : ∀ w ∈ Q.roots.toFinset, 1+‖w‖ ≤ c)
    (hE : ∀ i ∈ E.support, i.1 ∈ Q.roots.toFinset) (i : ℂ × ℕ) (hi : i ∈ E.support) :
    ‖i.1‖+1 ≤ c := by linarith [ha _ (hE i hi)]

private theorem not_root (hd : 0 < d) (ha : ∀ w ∈ Q.roots.toFinset, 1+‖w‖ ≤ c)
    (hz : 1+d*c < ‖1+(d:ℂ)*z‖) : z ∉ Q.roots.toFinset := fun h =>
  ne_pole_of_exterior hd (by linarith [ha z h]) hz rfl

/-- Theorem 1.4. The residue sum is of exponential type II with constant c. -/
theorem theorem_1_4_typeII (h₀ : (0:ℝ) ∈ T) (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t)
    (hu : ∀ t ∈ T, T.μ t ≤ H) (hPQ : P.degree < Q.degree)
    (reg : ∀ w ∈ Q.roots.toFinset, T.IsRegressive fun _ => w) (hc : 0 ≤ c)
    (ha : ∀ w ∈ Q.roots.toFinset, 1+‖w‖ ≤ c) :
    ∃ M, TypeIIData T (fun t => rationalInverse T P Q t 0) d H c M := by
  obtain ⟨E, hE, hF⟩ := exists_expansion hPQ
  refine ⟨∑ i ∈ E.support, ‖E i‖, typeII_congr (rationalInverse_eq_signal h₀ hd hl reg hE hF)
    (data_of_sample_bound h₀ hd hl hu hc (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun n => ?_)⟩
  rw [FractionExpansion.signal, partialFractionInverse_node _ _ _ _ _ h₀ hd hl]
  exact partialFraction_bound _ _ _ _ (fun j => T.mu_nonneg _) hc (poles_bound ha hE) n

/-- Theorem 1.4 on the whole region D. F = P/Q is strictly proper with regressive
poles, and c ≥ 1+|w| for each pole w. The inverse is the sum of residues. -/
theorem theorem_1_4 (h₀ : (0:ℝ) ∈ T) (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t)
    (hu : ∀ t ∈ T, T.μ t ≤ H) (hPQ : P.degree < Q.degree)
    (reg : ∀ w ∈ Q.roots.toFinset, T.IsRegressive fun _ => w) (hc : 0 ≤ c)
    (ha : ∀ w ∈ Q.roots.toFinset, 1+‖w‖ ≤ c) (hz : 1+d*c < ‖1+(d:ℂ)*z‖) :
    z ∈ convergenceDomain T (fun t => rationalInverse T P Q t 0) ∧
      laplaceIntegral T (fun t => rationalInverse T P Q t 0) z = P.eval z / Q.eval z := by
  obtain ⟨M, data⟩ := theorem_1_4_typeII h₀ hd hl hu hPQ reg hc ha
  refine ⟨⟨regressive_of_domain T hd hl hc hz,
    (theorem_1_1 T h₀ _ hd hl hu hc data.M_nonneg hz data.growth_bound).1⟩, ?_⟩
  obtain ⟨E, hE, hF⟩ := exists_expansion hPQ
  rw [laplaceIntegral_congr (rationalInverse_eq_signal h₀ hd hl reg hE hF),
    hF z (not_root hd ha hz)]
  exact theorem_1_4_rational T _ _ _ _ h₀ hd hl hu hc (poles_bound ha hE) hz

/-- Theorem 1.4 as printed, for every z with Re z > c. -/
theorem theorem_1_4_halfPlane (h₀ : (0:ℝ) ∈ T) (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t)
    (hu : ∀ t ∈ T, T.μ t ≤ H) (hPQ : P.degree < Q.degree)
    (reg : ∀ w ∈ Q.roots.toFinset, T.IsRegressive fun _ => w) (hc : 0 ≤ c)
    (ha : ∀ w ∈ Q.roots.toFinset, 1+‖w‖ ≤ c) (hz : c < z.re) :
    laplaceIntegral T (fun t => rationalInverse T P Q t 0) z = P.eval z / Q.eval z :=
  (theorem_1_4 h₀ hd hl hu hPQ reg hc ha (exterior_of_re hd hz)).2

/-- The contour remark after Theorem 1.4. On a scale of isolated points, any circle in
the region of convergence that encloses every pole gives the inversion formula. -/
theorem contour_inversion (h₀ : (0:ℝ) ∈ T) (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t)
    (hPQ : P.degree < Q.degree)
    (reg : ∀ w ∈ Q.roots.toFinset, T.IsRegressive fun _ => w) (hc : 0 ≤ c)
    {w : ℂ} {R : ℝ} (hR : 0 < R) (enclosed : ∀ p ∈ Q.roots.toFinset, p ∈ Metric.ball w R)
    (inD : ∀ ζ ∈ Metric.sphere w R, 1+d*c < ‖1+(d:ℂ)*ζ‖) (ht : t ∈ T) (ht₀ : 0 ≤ t) :
    (2*Real.pi*Complex.I)⁻¹ *
        ∮ ζ in C(w, R), T.deltaExp (fun _ => ζ) t 0 * (P.eval ζ / Q.eval ζ) =
      rationalInverse T P Q t 0 := by
  obtain ⟨E, hE, hF⟩ := exists_expansion hPQ
  obtain ⟨n, rfl⟩ := reaches_from h₀ ht ht₀ hd hl
  have onSphere (ζ : ℂ) (hζ : ζ ∈ Metric.sphere w R) :
      T.deltaExp (fun _ => ζ) (T.σ^[n] 0) 0 * (P.eval ζ / Q.eval ζ) =
        exponential (stepFrom T 0) ζ n * E.value ζ := by
    rw [deltaExp_orbit h₀ hd hl n fun j _ => by
      simpa only [stepFrom, Complex.real_smul] using (regressive_of_domain T hd hl hc
        (inD ζ hζ)).one_add_mu_smul_ne_zero (orbit_mem h₀ j), hF ζ fun h =>
      (Metric.mem_ball.mp (enclosed ζ h)).ne hζ]
  rw [circleIntegral.integral_congr hR.le onSphere, circle_expansion _ _ _ hR fun i hi =>
    (Metric.mem_ball.mp (enclosed _ (hE i hi))).ne, inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero,
    rationalInverse_orbit h₀ hd hl reg hE hF, Finset.filter_true_of_mem fun i hi =>
      Metric.mem_ball.mp (enclosed _ (hE i hi))]

/-- The function u_s(t) x(t,s) of Definition 2.1. -/
def rationalDelay (T : TimeScale) (P Q : ℂ[X]) (s t : ℝ) : ℂ :=
  if s ≤ t then rationalInverse T P Q t s else 0

private theorem rationalDelay_eq (hs : s ∈ T) (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t)
    (reg : ∀ w ∈ Q.roots.toFinset, T.IsRegressive fun _ => w)
    {E : FractionExpansion} (hE : ∀ i ∈ E.support, i.1 ∈ Q.roots.toFinset)
    (hF : ∀ ζ ∉ Q.roots.toFinset, P.eval ζ / Q.eval ζ = E.value ζ) (ht : t ∈ T) :
    rationalDelay T P Q s t = delayedPartialFraction T s E.support Prod.fst E Prod.snd t := by
  unfold rationalDelay
  split_ifs with h
  · exact rationalInverse_eq_delayed hs ht h hd hl reg hE hF
  · exact (delayedPartialFraction_before _ _ _ _ (not_le.mp h)).symm

/-- Definition 2.1. The delay of x by σ(τ) has transform X(z) e_{⊖z}(σ(τ),0). -/
theorem definition_2_1 (h₀ : (0:ℝ) ∈ T) (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t)
    (hu : ∀ t ∈ T, T.μ t ≤ H) (hPQ : P.degree < Q.degree)
    (reg : ∀ w ∈ Q.roots.toFinset, T.IsRegressive fun _ => w) (hc : 0 ≤ c)
    (ha : ∀ w ∈ Q.roots.toFinset, 1+‖w‖ ≤ c) (hτ : τ ∈ T) (hτ₀ : 0 ≤ τ)
    (hz : 1+d*c < ‖1+(d:ℂ)*z‖) :
    z ∈ convergenceDomain T (rationalDelay T P Q (T.σ τ)) ∧
      laplaceIntegral T (rationalDelay T P Q (T.σ τ)) z =
        P.eval z / Q.eval z * T.deltaExp (T.circleMinus fun _ => z) (T.σ τ) 0 := by
  obtain ⟨E, hE, hF⟩ := exists_expansion hPQ
  have same : EqOn (rationalDelay T P Q (T.σ τ))
      (delayedPartialFraction T (T.σ τ) E.support Prod.fst E Prod.snd) ((T : Set ℝ) ∩ Ici 0) :=
    fun t ht => rationalDelay_eq (T.sigma_mem hτ) hd hl reg hE hF ht.1
  rw [convergenceDomain_congr same, laplaceIntegral_congr same, hF z (not_root hd ha hz), mul_comm]
  exact definition_2_1_partial_fractions _ _ _ _ h₀ hd hl hu hτ hτ₀ hc (poles_bound ha hE) hz

/-- Definition 2.2, (f*g)(t) = ∫ f(τ) g(t,σ(τ)) Δτ, where g has transform P/Q. -/
def convolution (T : TimeScale) (f : ℝ → ℂ) (P Q : ℂ[X]) (t : ℝ) : ℂ :=
  T.deltaIntegral (fun u => f u * rationalInverse T P Q t (T.σ u)) 0 t

private theorem convolution_eq (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t)
    (reg : ∀ w ∈ Q.roots.toFinset, T.IsRegressive fun _ => w)
    {E : FractionExpansion} (hE : ∀ i ∈ E.support, i.1 ∈ Q.roots.toFinset)
    (hF : ∀ ζ ∉ Q.roots.toFinset, P.eval ζ / Q.eval ζ = E.value ζ) (f : ℝ → ℂ) :
    EqOn (convolution T f P Q) (E.convolve T f) ((T : Set ℝ) ∩ Ici 0) := fun t ht =>
  deltaIntegral_congr_points ht.2 fun u hu _ hut => by
    rw [rationalInverse_eq_delayed (T.sigma_mem hu) ht.1 (T.sigma_le_of_lt ht.1 hut) hd hl reg hE hF]

/-- Theorem 2.1. The transform of f*g is F(z)G(z) on Re_μ(z) > Re_μ(max c_f c_g). -/
theorem theorem_2_1 {f : ℝ → ℂ} {cf M : ℝ} (hf : TypeIIData T f d H cf M)
    (hPQ : P.degree < Q.degree) (reg : ∀ w ∈ Q.roots.toFinset, T.IsRegressive fun _ => w)
    (hc : 0 ≤ c) (ha : ∀ w ∈ Q.roots.toFinset, 1+‖w‖ ≤ c)
    (hz : 1+d*max cf c < ‖1+(d:ℂ)*z‖) :
    z ∈ convergenceDomain T (convolution T f P Q) ∧
      laplaceIntegral T (convolution T f P Q) z =
        laplaceIntegral T f z * laplaceIntegral T (fun t => rationalInverse T P Q t 0) z := by
  obtain ⟨E, hE, hF⟩ := exists_expansion hPQ
  have same := convolution_eq hf.d_pos hf.lower reg hE hF f
  rw [convergenceDomain_congr same, laplaceIntegral_congr same,
    laplaceIntegral_congr (rationalInverse_eq_signal hf.zero_mem hf.d_pos hf.lower reg hE hF)]
  exact theorem_2_1_rational hf _ _ _ _ hc (poles_bound ha hE) hz

/-- The integral in the growth estimate for f*g, in closed form. -/
private theorem growth_convolution (μ : ℕ → ℝ) (a b : ℝ) (n : ℕ) :
    (a-b) * ∑ j ∈ Finset.range n, μ j * growth μ a j * growth (shiftedGrid μ (j+1)) b (n-(j+1)) =
      growth μ a n - growth μ b n := by
  induction n with
  | zero => simp [growth]
  | succ n ih =>
    have e : ∑ j ∈ Finset.range n,
        μ j * growth μ a j * growth (shiftedGrid μ (j+1)) b (n+1-(j+1)) =
        (∑ j ∈ Finset.range n,
          μ j * growth μ a j * growth (shiftedGrid μ (j+1)) b (n-(j+1))) * (1+μ n*b) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj := Finset.mem_range.mp hj
      rw [show n+1-(j+1) = n-(j+1)+1 by omega, growth, shiftedGrid,
        show j+1+(n-(j+1)) = n by omega]
      ring
    rw [Finset.sum_range_succ, e, Nat.sub_self]
    simp only [growth]
    linear_combination (1+μ n*b) * ih

private theorem growth_mono {μ : ℕ → ℝ} (hm : ∀ n, 0 ≤ μ n) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (n : ℕ) : growth μ a n ≤ growth μ b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := hm n
    exact mul_le_mul ih (by gcongr) (by positivity) (growth_nonneg hm (ha.trans hab) n)

/-- The growth estimate in the proof of Theorem 2.1. If c_f ≠ c_g then f*g is of
exponential type II with constant max c_f c_g. -/
theorem convolution_typeII {f : ℝ → ℂ} {cf M : ℝ} (hf : TypeIIData T f d H cf M)
    (hPQ : P.degree < Q.degree) (reg : ∀ w ∈ Q.roots.toFinset, T.IsRegressive fun _ => w)
    (hc : 0 ≤ c) (ha : ∀ w ∈ Q.roots.toFinset, 1+‖w‖ ≤ c) (hne : cf ≠ c) :
    ∃ N, TypeIIData T (convolution T f P Q) d H (max cf c) (N/|cf-c|) := by
  obtain ⟨E, hE, hF⟩ := exists_expansion hPQ
  let N := ∑ i ∈ E.support, ‖E i‖
  have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hM := hf.M_nonneg
  have hμ (n : ℕ) : 0 ≤ step T n := T.mu_nonneg _
  have pos : 0 < |cf-c| := abs_pos.mpr (sub_ne_zero.mpr hne)
  refine ⟨M*N, typeII_congr (convolution_eq hf.d_pos hf.lower reg hE hF f)
    (data_of_sample_bound hf.zero_mem hf.d_pos hf.lower hf.upper (hc.trans (le_max_right _ _))
      (by positivity) fun n => ?_)⟩
  let S := ∑ j ∈ Finset.range n,
    step T j * growth (step T) cf j * growth (shiftedGrid (step T) (j+1)) c (n-(j+1))
  have bound : ‖E.convolve T f (node T n)‖ ≤ M*N*S := by
    rw [FractionExpansion.convolve, rationalConvolution_node T hf.zero_mem, gridConvolution,
      Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hj : j+1 ≤ n := Finset.mem_range.mp hj
    have e := congrFun (delayed_samples E.support Prod.fst E Prod.snd
      hf.zero_mem hf.d_pos hf.lower (j+1)) n
    simp only [Function.comp_apply, insertDelay, hj, ite_true] at e
    have h1 := sampled_growth hf j
    have h2 := partialFraction_bound E.support Prod.fst E Prod.snd
      (μ := shiftedGrid (step T) (j+1)) (fun _ => T.mu_nonneg _) hc (poles_bound ha hE) (n-(j+1))
    rw [e, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hμ j)]
    have g1 := growth_nonneg hμ hf.c_nonneg j
    calc _ ≤ step T j * (M * growth (step T) cf j) *
          (N * growth (shiftedGrid (step T) (j+1)) c (n-(j+1))) := by
          gcongr
          · exact mul_nonneg (hμ j) (mul_nonneg hM g1)
          · exact hμ j
      _ = _ := by ring
  have hS : S ≤ growth (step T) (max cf c) n / |cf-c| := by
    have closed := growth_convolution (step T) cf c n
    rw [le_div_iff₀ pos]
    calc S*|cf-c| ≤ |S*(cf-c)| := by rw [abs_mul]; gcongr; exact le_abs_self S
      _ = |growth (step T) cf n - growth (step T) c n| := by rw [← closed, mul_comm]
      _ ≤ _ := abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · linarith [growth_mono hμ hf.c_nonneg (le_max_left cf c) n, growth_nonneg hμ hc n]
    · linarith [growth_mono hμ hc (le_max_right cf c) n, growth_nonneg hμ hf.c_nonneg n]
  calc _ ≤ M*N*S := bound
    _ ≤ M*N*(growth (step T) (max cf c) n / |cf-c|) := by gcongr
    _ = _ := by ring

private theorem convolution_congr {f g : ℝ → ℂ} (h : EqOn f g ((T : Set ℝ) ∩ Ici 0)) :
    EqOn (convolution T f P Q) (convolution T g P Q) ((T : Set ℝ) ∩ Ici 0) := fun _ ht =>
  deltaIntegral_congr_points ht.2 fun u hu h0 _ => by rw [h ⟨hu, h0⟩]

variable {P₁ Q₁ P₂ Q₂ P₃ Q₃ : ℂ[X]}

/-- The convolution product is commutative. -/
theorem convolution_comm_rational (h₀ : (0:ℝ) ∈ T) (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t)
    (hu : ∀ t ∈ T, T.μ t ≤ H) (h₁ : P₁.degree < Q₁.degree) (h₂ : P₂.degree < Q₂.degree)
    (r₁ : ∀ w ∈ Q₁.roots.toFinset, T.IsRegressive fun _ => w)
    (r₂ : ∀ w ∈ Q₂.roots.toFinset, T.IsRegressive fun _ => w) :
    EqOn (convolution T (fun t => rationalInverse T P₁ Q₁ t 0) P₂ Q₂)
      (convolution T (fun t => rationalInverse T P₂ Q₂ t 0) P₁ Q₁) ((T : Set ℝ) ∩ Ici 0) := by
  obtain ⟨E₁, hE₁, hF₁⟩ := exists_expansion h₁
  obtain ⟨E₂, hE₂, hF₂⟩ := exists_expansion h₂
  have s₁ := rationalInverse_eq_signal h₀ hd hl r₁ hE₁ hF₁
  have s₂ := rationalInverse_eq_signal h₀ hd hl r₂ hE₂ hF₂
  exact ((convolution_congr s₁).trans (convolution_eq hd hl r₂ hE₂ hF₂ _)).trans
    ((FractionExpansion.convolution_commutative h₀ hd hl hu E₁ E₂).trans
      ((convolution_congr s₂).trans (convolution_eq hd hl r₁ hE₁ hF₁ _)).symm)

private theorem product_degree (h₁ : P₁.degree < Q₁.degree) (h₂ : P₂.degree < Q₂.degree) :
    (P₁*P₂).degree < (Q₁*Q₂).degree := by
  have q₁ : Q₁ ≠ 0 := by rintro rfl; simp at h₁
  have q₂ : Q₂ ≠ 0 := by rintro rfl; simp at h₂
  by_cases hp : P₁*P₂ = 0
  · rw [hp, degree_zero]; exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr (mul_ne_zero q₁ q₂))
  have p₁ := left_ne_zero_of_mul hp
  have p₂ := right_ne_zero_of_mul hp
  rw [degree_eq_natDegree p₁, degree_eq_natDegree q₁, Nat.cast_lt] at h₁
  rw [degree_eq_natDegree p₂, degree_eq_natDegree q₂, Nat.cast_lt] at h₂
  rw [degree_eq_natDegree hp, degree_eq_natDegree (mul_ne_zero q₁ q₂), natDegree_mul p₁ p₂,
    natDegree_mul q₁ q₂, Nat.cast_lt]
  omega

private theorem product_reg (h₁ : P₁.degree < Q₁.degree) (h₂ : P₂.degree < Q₂.degree)
    (r₁ : ∀ w ∈ Q₁.roots.toFinset, T.IsRegressive fun _ => w)
    (r₂ : ∀ w ∈ Q₂.roots.toFinset, T.IsRegressive fun _ => w) (w : ℂ)
    (hw : w ∈ (Q₁*Q₂).roots.toFinset) : T.IsRegressive fun _ => w := by
  have q₁ : Q₁ ≠ 0 := by rintro rfl; simp at h₁
  have q₂ : Q₂ ≠ 0 := by rintro rfl; simp at h₂
  rw [Multiset.mem_toFinset, roots_mul (mul_ne_zero q₁ q₂), Multiset.mem_add] at hw
  exact hw.elim (fun h => r₁ w (Multiset.mem_toFinset.mpr h))
    fun h => r₂ w (Multiset.mem_toFinset.mpr h)

/-- g*h is the inverse transform of G(z)H(z). -/
theorem convolution_rational (h₀ : (0:ℝ) ∈ T) (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t)
    (hu : ∀ t ∈ T, T.μ t ≤ H) (h₁ : P₁.degree < Q₁.degree) (h₂ : P₂.degree < Q₂.degree)
    (r₁ : ∀ w ∈ Q₁.roots.toFinset, T.IsRegressive fun _ => w)
    (r₂ : ∀ w ∈ Q₂.roots.toFinset, T.IsRegressive fun _ => w) :
    EqOn (convolution T (fun t => rationalInverse T P₁ Q₁ t 0) P₂ Q₂)
      (fun t => rationalInverse T (P₁*P₂) (Q₁*Q₂) t 0) ((T : Set ℝ) ∩ Ici 0) := by
  have bnd (S : Finset ℂ) (w : ℂ) (hw : w ∈ S) : 1+‖w‖ ≤ 1+∑ v ∈ S, ‖v‖ := by
    have := Finset.single_le_sum (f := fun v : ℂ => ‖v‖) (fun v _ => norm_nonneg v) hw
    linarith
  have cp (S : Finset ℂ) : 0 ≤ 1+∑ v ∈ S, ‖v‖ := by positivity
  obtain ⟨M₁, d₁⟩ := theorem_1_4_typeII h₀ hd hl hu h₁ r₁ (cp _) (bnd _)
  have h₃ := product_degree h₁ h₂
  have r₃ := product_reg h₁ h₂ r₁ r₂
  obtain ⟨M₃, d₃⟩ := theorem_1_4_typeII h₀ hd hl hu h₃ r₃ (cp _) (bnd _)
  have c₂ : 0 ≤ 1+(1+∑ v ∈ Q₁.roots.toFinset, ‖v‖)+(1+∑ v ∈ Q₂.roots.toFinset, ‖v‖) :=
    add_nonneg (add_nonneg zero_le_one (cp _)) (cp _)
  have hne : 1+∑ v ∈ Q₁.roots.toFinset, ‖v‖ ≠
      1+(1+∑ v ∈ Q₁.roots.toFinset, ‖v‖)+(1+∑ v ∈ Q₂.roots.toFinset, ‖v‖) := by
    linarith [cp Q₂.roots.toFinset] |> ne_of_lt
  have b₂ (w : ℂ) (hw : w ∈ Q₂.roots.toFinset) :
      1+‖w‖ ≤ 1+(1+∑ v ∈ Q₁.roots.toFinset, ‖v‖)+(1+∑ v ∈ Q₂.roots.toFinset, ‖v‖) := by
    linarith [bnd _ w hw, cp Q₁.roots.toFinset]
  obtain ⟨N, dc⟩ := convolution_typeII d₁ h₂ r₂ c₂ b₂ hne
  refine theorem_1_5_of_typeII dc d₃ ?_
  filter_upwards [eventually_hilger_exterior hd (max (1+∑ v ∈ Q₁.roots.toFinset, ‖v‖)
      (1+(1+∑ v ∈ Q₁.roots.toFinset, ‖v‖)+(1+∑ v ∈ Q₂.roots.toFinset, ‖v‖))),
    eventually_hilger_exterior hd (1+∑ v ∈ (Q₁*Q₂).roots.toFinset, ‖v‖)] with z hz hz₃
  have up {v : ℝ} (hv : v ≤ max (1+∑ v ∈ Q₁.roots.toFinset, ‖v‖)
      (1+(1+∑ v ∈ Q₁.roots.toFinset, ‖v‖)+(1+∑ v ∈ Q₂.roots.toFinset, ‖v‖))) :
      1+d*v < ‖1+(d:ℂ)*z‖ := lt_of_le_of_lt (by gcongr) hz
  rw [(theorem_2_1 d₁ h₂ r₂ c₂ b₂ hz).2,
    (theorem_1_4 h₀ hd hl hu h₁ r₁ (cp _) (bnd _) (up (le_max_left _ _))).2,
    (theorem_1_4 h₀ hd hl hu h₂ r₂ c₂ b₂ (up (le_max_right _ _))).2,
    (theorem_1_4 h₀ hd hl hu h₃ r₃ (cp _) (bnd _) hz₃).2, eval_mul, eval_mul, div_mul_div_comm]

/-- The convolution product is associative. By `convolution_rational`, g*h has
transform P₂P₃/(Q₂Q₃), which is the right operand of the outer convolution f*(g*h). -/
theorem convolution_assoc_rational (h₀ : (0:ℝ) ∈ T) (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t)
    (hu : ∀ t ∈ T, T.μ t ≤ H) (h₁ : P₁.degree < Q₁.degree) (h₂ : P₂.degree < Q₂.degree)
    (h₃ : P₃.degree < Q₃.degree) (r₁ : ∀ w ∈ Q₁.roots.toFinset, T.IsRegressive fun _ => w)
    (r₂ : ∀ w ∈ Q₂.roots.toFinset, T.IsRegressive fun _ => w)
    (r₃ : ∀ w ∈ Q₃.roots.toFinset, T.IsRegressive fun _ => w) :
    EqOn (convolution T (convolution T (fun t => rationalInverse T P₁ Q₁ t 0) P₂ Q₂) P₃ Q₃)
      (convolution T (fun t => rationalInverse T P₁ Q₁ t 0) (P₂*P₃) (Q₂*Q₃))
      ((T : Set ℝ) ∩ Ici 0) := by
  have left := (convolution_congr (P := P₃) (Q := Q₃)
    (convolution_rational h₀ hd hl hu h₁ h₂ r₁ r₂)).trans
    (convolution_rational h₀ hd hl hu (product_degree h₁ h₂) h₃ (product_reg h₁ h₂ r₁ r₂) r₃)
  have right := convolution_rational h₀ hd hl hu h₁ (product_degree h₂ h₃) r₁
    (product_reg h₂ h₃ r₂ r₃)
  rw [mul_assoc, mul_assoc] at left
  exact left.trans right.symm

end
end LaplaceRevisited.AFTS
