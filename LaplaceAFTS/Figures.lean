import LaplaceAFTS.RationalResidue
import LaplaceAFTS.FunctionalUniqueness
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Figures 3 and 4 as commutative diagrams of bijections.
Figure 3 fixes a delay τ in T. Its corners consist of the functions whose
transforms are G(z)e^{-zτ} on ℝ and G(z)e_{⊖z}(τ,0) on T, for G as in Theorem 1.4.
Figure 4 has the functionals aδ₀+f with f from Figure 3 at τ = 0. -/

namespace LaplaceRevisited.AFTS
open Set Filter Topology Polynomial Bornology MeasureTheory
noncomputable section

variable {T : TimeScale} {τ t d H c : ℝ} {z : ℂ}

/-- Residues depend only on the values near, but not at, the point. -/
theorem residue_congr {f g : ℂ → ℂ} {w : ℂ} (h : ∀ᶠ ζ in 𝓝[≠] w, f ζ = g ζ) :
    residue f w = residue g w := by
  obtain ⟨ε, hε, small⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  unfold residue limUnder
  congr 1
  refine Filter.map_congr ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hε)] with r h0 hr
  have h0 : 0 < r := h0
  rw [circleIntegral.integral_congr h0.le fun ζ hζ => ?_]
  have hζ' : dist ζ w = r := hζ
  exact small (hζ' ▸ hr) fun e => by
    rw [e, dist_self] at hζ'; exact h0.ne hζ'

/-- The residue at w of an entire function times a partial-fraction table. -/
private theorem residue_entire {g : ℂ → ℂ} (hg : Differentiable ℂ g) (E : FractionExpansion)
    (w : ℂ) : residue (fun ζ => g ζ * E.value ζ) w =
      ∑ i ∈ E.support with i.1 = w, E i * (iteratedDeriv i.2 g i.1 / i.2.factorial) := by
  classical
  refine residue_eq ?_
  have far : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i ∈ E.support, i.1 ≠ w → r < dist i.1 w := by
    refine (Filter.eventually_all_finset _).2 fun i _ => ?_
    by_cases hp : i.1 = w
    · exact .of_forall fun _ h => absurd hp h
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (dist_pos.2 hp))] with r hr _ using hr
  filter_upwards [far, self_mem_nhdsWithin] with r hr h0
  have h0 : 0 < r := h0
  have ne (i) (hi : i ∈ E.support) (ζ : ℂ) (hζ : ζ ∈ Metric.sphere w r) : ζ-i.1 ≠ 0 := by
    refine sub_ne_zero.mpr ?_
    rintro rfl
    have hζ : dist i.1 w = r := hζ
    by_cases e : i.1 = w
    · rw [e, dist_self] at hζ; exact h0.ne hζ
    · exact (hr i hi e).ne' hζ
  have expand (ζ : ℂ) : g ζ * E.value ζ =
      ∑ i ∈ E.support, E i * (g ζ * (ζ-i.1)⁻¹^(i.2+1)) := by
    rw [FractionExpansion.value_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [expand]
  rw [circleIntegral.integral_fun_sum]
  · rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [circleIntegral.integral_const_mul]
    split_ifs with h
    · have e := hg.differentiableOn.circleIntegral_one_div_sub_center_pow_smul (c := i.1) h0 i.2
      simp only [smul_eq_mul] at e
      have e' : ∮ ζ in C(w, r), g ζ * (ζ-i.1)⁻¹^(i.2+1) =
          2*Real.pi*Complex.I / i.2.factorial * iteratedDeriv i.2 g i.1 := by
        rw [← e, h]
        congr 1
        funext ζ
        rw [inv_pow, one_div, mul_comm]
      rw [e']; ring
    · have hd : DifferentiableOn ℂ (fun ζ => g ζ * (ζ-i.1)⁻¹^(i.2+1)) (Metric.closedBall w r) := by
        refine hg.differentiableOn.mul
          (DifferentiableOn.pow (DifferentiableOn.inv (by fun_prop) fun ζ hζ => ?_) _)
        refine sub_ne_zero.mpr ?_
        rintro rfl
        exact (hr i hi h).not_ge hζ
      rw [(hd.mono Metric.closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero h0.le]
      simp
  · intro i hi
    refine ContinuousOn.circleIntegrable h0.le (continuousOn_const.mul
      (hg.continuous.continuousOn.mul (ContinuousOn.pow (ContinuousOn.inv₀ (by fun_prop) (ne i hi)) _)))

/-! ### The classical transform -/

private theorem monomial_integral (k : ℕ) {a : ℂ} (ha : 0 < a.re) :
    IntegrableOn (fun t : ℝ => (t:ℂ)^k * Complex.exp (-a*t)) (Ioi 0) ∧
      ∫ t in Ioi (0:ℝ), (t:ℂ)^k * Complex.exp (-a*t) = k.factorial * a⁻¹^(k+1) := by
  have int (k : ℕ) : IntegrableOn (fun t : ℝ => (t:ℂ)^k * Complex.exp (-a*t)) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := k) (b := a.re)
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith) one_pos ha
    refine Integrable.mono' h (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht : 0 < t := ht
    simp [Complex.norm_exp, abs_of_pos ht]
  refine ⟨int k, ?_⟩
  have h0 : a ≠ 0 := fun h => by rw [h] at ha; simp at ha
  induction k with
  | zero =>
    have := integral_exp_mul_complex_Ioi (a := -a) (by simpa using ha) 0
    simpa [neg_div_neg_eq] using this
  | succ k ih =>
    have lim : Tendsto (fun t : ℝ => (t:ℂ)^(k+1) * Complex.exp (-a*t)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k+1:ℕ) a.re ha).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [Real.rpow_natCast]
      simp [Complex.norm_exp, abs_of_pos ht]
    have der (t : ℝ) : HasDerivAt (fun t : ℝ => (t:ℂ)^(k+1) * Complex.exp (-a*t))
        ((k+1) * ((t:ℂ)^k * Complex.exp (-a*t)) - a * ((t:ℂ)^(k+1) * Complex.exp (-a*t))) t := by
      have h1 : HasDerivAt (fun ζ : ℂ => ζ^(k+1) * Complex.exp (-a*ζ))
          ((k+1) * ((t:ℂ)^k * Complex.exp (-a*t)) - a * ((t:ℂ)^(k+1) * Complex.exp (-a*t)))
          (t:ℂ) := by
        refine ((hasDerivAt_pow (k+1) (t:ℂ)).mul
          (((hasDerivAt_id (t:ℂ)).const_mul (-a)).cexp)).congr_deriv ?_
        rw [Nat.add_sub_cancel, id]
        push_cast
        ring
      exact h1.comp_ofReal
    have ftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t (_ : t ∈ Ici (0:ℝ)) => der t)
      (((int k).const_mul _).sub ((int (k+1)).const_mul _)) lim
    rw [integral_sub ((int k).const_mul _) ((int (k+1)).const_mul _), integral_const_mul,
      integral_const_mul, ih] at ftc
    simp only [Complex.ofReal_zero, ne_eq, Nat.succ_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, sub_zero] at ftc
    refine mul_left_cancel₀ h0 ((sub_eq_zero.mp ftc).symm.trans ?_)
    rw [Nat.factorial_succ, pow_succ _ (k+1)]
    push_cast
    field_simp

private theorem monomial_transform (k : ℕ) {w : ℂ} (hz : w.re < z.re) :
    IntegrableOn (fun t : ℝ => (t:ℂ)^k * Complex.exp (w*t) * Complex.exp (-z*t)) (Ioi 0) ∧
      ∫ t in Ioi (0:ℝ), (t:ℂ)^k * Complex.exp (w*t) * Complex.exp (-z*t) =
        k.factorial * (z-w)⁻¹^(k+1) := by
  have e : (fun t : ℝ => (t:ℂ)^k * Complex.exp (w*t) * Complex.exp (-z*t)) =
      fun t : ℝ => (t:ℂ)^k * Complex.exp (-(z-w)*t) := by
    funext t
    rw [mul_assoc, ← Complex.exp_add]
    ring_nf
  rw [e]
  exact monomial_integral k (by simpa using hz)

/-- The rational factors G of Theorem 1.4, in lowest terms: strictly proper with
regressive poles. -/
def Factor (T : TimeScale) : Set (RatFunc ℂ) :=
  {G | G.num.degree < G.denom.degree ∧ ∀ w ∈ G.denom.roots.toFinset, T.IsRegressive fun _ => w}

/-- The value G(z). -/
def value (G : RatFunc ℂ) (z : ℂ) : ℂ := G.num.eval z / G.denom.eval z

/-- An element G(z)e^{-zτ} of the space 𝒞. -/
def realTransform (τ : ℝ) (G : RatFunc ℂ) (z : ℂ) : ℂ := value G z * Complex.exp (-z*τ)

/-- An element G(z)e_{⊖z}(τ,0) of the space 𝒟. -/
def scaleTransform (T : TimeScale) (τ : ℝ) (G : RatFunc ℂ) (z : ℂ) : ℂ :=
  value G z * T.deltaExp (T.circleMinus fun _ => z) τ 0

/-- The function on ℝ given by ∑ Res e^{zt} F(z) for t ≥ τ and by zero for t < τ. -/
def realSignal (τ : ℝ) (G : RatFunc ℂ) (t : ℝ) : ℂ :=
  if τ ≤ t then ∑ w ∈ G.denom.roots.toFinset,
    residue (fun ζ => Complex.exp (ζ*t) * realTransform τ G ζ) w else 0

open Classical in
/-- The function on T given by ∑ Res e_z(t,0) F(z) for t ≥ τ and by zero for t < τ.
It is extended by zero to the points of ℝ outside T. -/
def scaleSignal (T : TimeScale) (τ : ℝ) (G : RatFunc ℂ) (t : ℝ) : ℂ :=
  if t ∈ T ∧ τ ≤ t then ∑ w ∈ G.denom.roots.toFinset,
    residue (fun ζ => T.deltaExp (fun _ => ζ) t 0 * scaleTransform T τ G ζ) w else 0

private theorem realSignal_eq {G : RatFunc ℂ} {E : FractionExpansion}
    (hE : ∀ i ∈ E.support, i.1 ∈ G.denom.roots.toFinset)
    (hF : ∀ ζ ∉ G.denom.roots.toFinset, value G ζ = E.value ζ) (ht : τ ≤ t) :
    realSignal τ G t = ∑ i ∈ E.support,
      E i / i.2.factorial * (((t-τ:ℝ):ℂ)^i.2 * Complex.exp (i.1*(t-τ:ℝ))) := by
  classical
  rw [realSignal, ite_eq_left ht, ← Finset.sum_fiberwise_of_maps_to hE]
  refine Finset.sum_congr rfl fun w _ => ?_
  have off : ∀ᶠ ζ in 𝓝[≠] w, ζ ∉ G.denom.roots.toFinset := by
    have : ∀ᶠ ζ in 𝓝[≠] w, ∀ p ∈ G.denom.roots.toFinset, ζ ≠ p := by
      refine (Filter.eventually_all_finset _).2 fun p _ => ?_
      by_cases hp : w = p
      · subst hp; exact self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hp)
    exact this.mono fun ζ h hm => h ζ hm rfl
  rw [residue_congr (g := fun ζ => Complex.exp (((t-τ:ℝ):ℂ)*ζ) * E.value ζ) (off.mono fun ζ hζ => by
      rw [realTransform, hF ζ hζ, mul_left_comm, ← Complex.exp_add, mul_comm]
      congr 2; push_cast; ring), residue_entire (by fun_prop)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedDeriv_cexp_const_mul]
  simp only
  rw [mul_comm i.1]
  ring

private theorem factor_expansion {G : RatFunc ℂ} (hG : G.num.degree < G.denom.degree) :
    ∃ E : FractionExpansion, (∀ i ∈ E.support, i.1 ∈ G.denom.roots.toFinset) ∧
      ∀ ζ ∉ G.denom.roots.toFinset, value G ζ = E.value ζ := exists_expansion hG

/-- A bound for the poles of G. -/
def poleBound (G : RatFunc ℂ) : ℝ := 1 + ∑ w ∈ G.denom.roots.toFinset, ‖w‖

private theorem poleBound_nonneg (G : RatFunc ℂ) : 0 ≤ poleBound G := by
  unfold poleBound; positivity

private theorem le_poleBound (G : RatFunc ℂ) (w : ℂ) (hw : w ∈ G.denom.roots.toFinset) :
    1+‖w‖ ≤ poleBound G := by
  have := Finset.single_le_sum (f := fun v : ℂ => ‖v‖) (fun v _ => norm_nonneg v) hw
  unfold poleBound; linarith

private theorem re_lt (G : RatFunc ℂ) (hz : poleBound G < z.re) (w : ℂ)
    (hw : w ∈ G.denom.roots.toFinset) : w.re < z.re := by
  linarith [le_poleBound G w hw, Complex.re_le_norm w]

/-- The arrow L on ℝ: the Laplace integral of the residue function is G(z)e^{-zτ}. -/
theorem realSignal_transform (hτ : 0 ≤ τ) {G : RatFunc ℂ} (hG : G.num.degree < G.denom.degree)
    (hz : poleBound G < z.re) :
    IntegrableOn (fun t : ℝ => realSignal τ G t * Complex.exp (-z*t)) (Ioi 0) ∧
      ∫ t in Ioi (0:ℝ), realSignal τ G t * Complex.exp (-z*t) = realTransform τ G z := by
  obtain ⟨E, hE, hF⟩ := factor_expansion hG
  let h : ℝ → ℂ := fun s => ∑ i ∈ E.support,
    E i / i.2.factorial * ((s:ℂ)^i.2 * Complex.exp (i.1*s) * Complex.exp (-z*s))
  have mono (i) (hi : i ∈ E.support) := monomial_transform (z := z) i.2 (re_lt G hz _ (hE i hi))
  have hint : IntegrableOn h (Ioi 0) :=
    integrable_finsetSum _ fun i hi => (mono i hi).1.const_mul _
  have hval : ∫ s in Ioi (0:ℝ), h s = value G z := by
    rw [integral_finsetSum _ fun i hi => (mono i hi).1.const_mul _,
      hF z fun hm => (re_lt G hz z hm).false, FractionExpansion.value_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_const_mul, (mono i hi).2]
    have := Nat.cast_ne_zero (R := ℂ).mpr i.2.factorial_ne_zero
    field_simp
  have ae : (Ioi (0:ℝ)).indicator (fun t => realSignal τ G t * Complex.exp (-z*t)) =ᵐ[volume]
      fun t => Complex.exp (-z*τ) * (Ioi (0:ℝ)).indicator h (t-τ) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := volume) τ)] with t ht
    have ht : t ≠ τ := ht
    by_cases hlt : τ < t
    · rw [indicator_of_mem (show t ∈ Ioi (0:ℝ) from hτ.trans_lt hlt),
        indicator_of_mem (show t-τ ∈ Ioi (0:ℝ) from sub_pos.mpr hlt), realSignal_eq hE hF hlt.le,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : Complex.exp (-z*t) = Complex.exp (-z*τ) * Complex.exp (-z*(t-τ:ℝ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [e]; ring
    · have hn : ¬ τ ≤ t := fun h' => hlt (lt_of_le_of_ne h' ht.symm)
      rw [indicator_of_notMem (show t-τ ∉ Ioi (0:ℝ) from fun h' => hlt (sub_pos.mp h')), mul_zero]
      simp [indicator, realSignal, hn]
  have shifted : Integrable fun t : ℝ => (Ioi (0:ℝ)).indicator h (t-τ) :=
    ((integrable_indicator_iff measurableSet_Ioi).mpr hint).comp_sub_right τ
  refine ⟨(integrable_indicator_iff measurableSet_Ioi).mp ((shifted.const_mul _).congr ae.symm), ?_⟩
  rw [← integral_indicator measurableSet_Ioi, integral_congr_ae ae, integral_const_mul,
    integral_sub_right_eq_self (fun s => (Ioi (0:ℝ)).indicator h s), integral_indicator
    measurableSet_Ioi, hval, realTransform, mul_comm]

/-! ### The transform on T -/

private theorem kernel_orbit (h₀ : (0:ℝ) ∈ T) (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t) (n : ℕ)
    (hz : ∀ j < n, 1+(step T j:ℂ)*z ≠ 0) :
    T.deltaExp (T.circleMinus fun _ => z) (node T n) 0 = (exponential (step T) z n)⁻¹ := by
  classical
  let p : ℝ → ℂ := fun u => if 1+(T.μ u:ℂ)*z = 0 then 0 else z
  have hp : T.IsRegressive p := ⟨rd_of_lower hd hl p, fun u _ => by
    simp only [p, Complex.real_smul]
    split_ifs with h
    · simp
    · exact h⟩
  have mono : Monotone (node T) := monotone_nat_of_le_succ fun n => T.le_sigma _
  have at_ (u : ℝ) (hu : u ∈ T) (h0 : 0 ≤ u) (hun : u < node T n) : p u = z := by
    obtain ⟨j, rfl⟩ := exists_node_eq h₀ hd hl hu h0
    exact ite_eq_right (hz j (by by_contra h; exact hun.not_ge (mono (not_lt.mp h))))
  have h0n : (0:ℝ) ≤ node T n := mono (Nat.zero_le n)
  have e1 : T.deltaExp (T.circleMinus fun _ => z) (node T n) 0 =
      T.deltaExp (T.circleMinus p) (node T n) 0 := by
    have := deltaIntegral_congr_points (T := T) h0n
      (f := fun u => TimeScale.cylinder (T.μ u) (T.circleMinus (fun _ => z) u))
      (g := fun u => TimeScale.cylinder (T.μ u) (T.circleMinus p u))
      fun u hu h0 hun => by simp only [TimeScale.circleMinus, at_ u hu h0 hun]
    rw [TimeScale.deltaExp, TimeScale.deltaExp, this]
  have same (m : ℕ) (hm : m ≤ n) : T.deltaExp p (node T m) 0 = exponential (step T) z m := by
    induction m with
    | zero => exact T.deltaExp_self p 0
    | succ m ih =>
      have hpm : p (node T m) = z := ite_eq_right (hz m (by omega))
      change T.deltaExp p (T.σ (node T m)) 0 = _
      rw [exponential, T.deltaExp_sigma hp (node_mem T h₀ m) h₀, ih (by omega), hpm,
        Complex.real_smul]
      exact mul_comm _ _
  rw [e1, T.deltaExp_circleMinus hp (node_mem T h₀ n) h₀, same n le_rfl]

private theorem orbit_node (T : TimeScale) (j n : ℕ) : T.σ^[n] (node T j) = node T (j+n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

private theorem exponential_split (μ : ℕ → ℝ) (j n : ℕ) :
    exponential μ z (j+n) = exponential μ z j * exponential (fun i => μ (j+i)) z n := by
  induction n with
  | zero => simp [exponential]
  | succ n ih => rw [← add_assoc, exponential, ih, exponential, mul_assoc]

private theorem exponential_ne {μ : ℕ → ℝ} {n : ℕ} (h : ∀ j < n, 1+(μ j:ℂ)*z ≠ 0) :
    exponential μ z n ≠ 0 := by
  induction n with
  | zero => exact one_ne_zero
  | succ n ih => exact mul_ne_zero (ih fun j hj => h j (by omega)) (h n (by omega))

/-- The residue formula in Figure 3 is the delay of Definition 2.1. -/
theorem scaleSignal_eq_delay (h₀ : (0:ℝ) ∈ T) (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t)
    (hτ : τ ∈ T) (hτ₀ : 0 ≤ τ) {G : RatFunc ℂ}
    (reg : ∀ w ∈ G.denom.roots.toFinset, T.IsRegressive fun _ => w) (ht : t ∈ T) :
    scaleSignal T τ G t = rationalDelay T G.num G.denom τ t := by
  unfold scaleSignal rationalDelay
  by_cases hτt : τ ≤ t
  · rw [ite_eq_left ⟨ht, hτt⟩, ite_eq_left hτt, rationalInverse]
    refine Finset.sum_congr rfl fun w hw => residue_congr (nhdsWithin_le_nhds ?_)
    obtain ⟨j, rfl⟩ := exists_node_eq h₀ hd hl hτ hτ₀
    obtain ⟨n, rfl⟩ := reaches_from hτ ht hτt hd hl
    have near : ∀ᶠ ζ in 𝓝 w, ∀ i ∈ Finset.range (j+n), 1+(step T i:ℂ)*ζ ≠ 0 := by
      refine (Filter.eventually_all_finset _).2 fun i _ => ?_
      refine ContinuousAt.eventually_ne (by fun_prop) ?_
      simpa only [Complex.real_smul] using
        (reg w hw).one_add_mu_smul_ne_zero (node_mem T h₀ i)
    filter_upwards [near] with ζ hζ
    have hζ (i : ℕ) (hi : i < j+n) := hζ i (Finset.mem_range.mpr hi)
    have grid : stepFrom T (node T j) = fun i => step T (j+i) :=
      funext fun i => congrArg T.μ (orbit_node T j i)
    have grid₀ : stepFrom T 0 = step T := funext fun i => congrArg T.μ
      ((orbit_node T 0 i).trans (by rw [Nat.zero_add]))
    have e0 : T.σ^[n] (node T j) = T.σ^[j+n] 0 := by
      rw [orbit_node]; exact ((orbit_node T 0 (j+n)).trans (by rw [Nat.zero_add])).symm
    rw [deltaExp_orbit hτ hd hl n fun i hi => by rw [grid]; exact hζ _ (by omega), e0,
      deltaExp_orbit h₀ hd hl (j+n) fun i hi => by rw [grid₀]; exact hζ i hi, scaleTransform,
      kernel_orbit h₀ hd hl j fun i hi => hζ i (by omega), grid, grid₀, exponential_split, value]
    have := exponential_ne (μ := step T) (z := ζ) (n := j) fun i hi => hζ i (by omega)
    field_simp
  · rw [ite_eq_right fun h => hτt h.2, ite_eq_right hτt]

/-- The arrow L on T: the Laplace integral of the residue function is G(z)e_{⊖z}(τ,0). -/
theorem scaleSignal_transform (h₀ : (0:ℝ) ∈ T) (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t)
    (hu : ∀ t ∈ T, T.μ t ≤ H) (hτ : τ ∈ T) (hτ₀ : 0 ≤ τ) {G : RatFunc ℂ} (hG : G ∈ Factor T)
    (hz : poleBound G < z.re) :
    z ∈ convergenceDomain T (scaleSignal T τ G) ∧
      laplaceIntegral T (scaleSignal T τ G) z = scaleTransform T τ G z := by
  have same : EqOn (scaleSignal T τ G) (rationalDelay T G.num G.denom τ) ((T : Set ℝ) ∩ Ici 0) :=
    fun t ht => scaleSignal_eq_delay h₀ hd hl hτ hτ₀ hG.2 ht.1
  have ext := exterior_of_re hd hz
  rw [convergenceDomain_congr same, laplaceIntegral_congr same]
  obtain ⟨j, rfl⟩ := exists_node_eq h₀ hd hl hτ hτ₀
  cases j with
  | succ j =>
    have mono : Monotone (node T) := monotone_nat_of_le_succ fun n => T.le_sigma _
    exact definition_2_1 h₀ hd hl hu hG.1 hG.2 (poleBound_nonneg G) (le_poleBound G)
      (node_mem T h₀ j) (mono (Nat.zero_le j)) ext
  | zero =>
    have e : EqOn (rationalDelay T G.num G.denom (node T 0))
        (fun t => rationalInverse T G.num G.denom t 0) ((T : Set ℝ) ∩ Ici 0) :=
      fun t ht => ite_eq_left ht.2
    rw [convergenceDomain_congr e, laplaceIntegral_congr e]
    have := theorem_1_4 h₀ hd hl hu hG.1 hG.2 (poleBound_nonneg G) (le_poleBound G) ext
    refine ⟨this.1, this.2.trans ?_⟩
    simp [scaleTransform, value, node]

/-! ### The transforms determine the rational factor -/

private theorem factor_ext {G K : RatFunc ℂ} (c : ℝ)
    (h : ∀ z : ℂ, c < z.re → value G z = value K z) : G = K := by
  have hp : G.num * K.denom = K.num * G.denom := by
    refine eq_of_infinite_eval_eq _ _ ?_
    let m := max c (max (poleBound G) (poleBound K))
    refine (infinite_of_injective_forall_mem (f := fun n : ℕ => ((m+1+n:ℝ):ℂ))
      (fun a b hab => by simpa using hab) fun n => ?_)
    have big : m < ((m+1+n:ℝ):ℂ).re := by
      rw [Complex.ofReal_re]; have := Nat.cast_nonneg (α := ℝ) n; linarith
    have hG0 : G.denom.eval ((m+1+n:ℝ):ℂ) ≠ 0 := fun h0 =>
      (re_lt G (((le_max_left _ _).trans (le_max_right _ _)).trans_lt big) _
        (Multiset.mem_toFinset.mpr ((mem_roots G.denom_ne_zero).mpr h0))).false
    have hK0 : K.denom.eval ((m+1+n:ℝ):ℂ) ≠ 0 := fun h0 =>
      (re_lt K (((le_max_right _ _).trans (le_max_right _ _)).trans_lt big) _
        (Multiset.mem_toFinset.mpr ((mem_roots K.denom_ne_zero).mpr h0))).false
    have := h _ ((le_max_left _ _).trans_lt big)
    rw [value, value, div_eq_div_iff hG0 hK0] at this
    simpa only [mem_ofPred_eq, eval_mul] using this
  rw [← RatFunc.num_div_denom G, ← RatFunc.num_div_denom K,
    div_eq_div_iff (RatFunc.algebraMap_ne_zero G.denom_ne_zero)
      (RatFunc.algebraMap_ne_zero K.denom_ne_zero), ← map_mul, ← map_mul, hp]

private theorem realTransform_ext {G K : RatFunc ℂ} (c : ℝ)
    (h : ∀ z : ℂ, c < z.re → realTransform τ G z = realTransform τ K z) : G = K :=
  factor_ext c fun z hz => mul_right_cancel₀ (Complex.exp_ne_zero _) (h z hz)

private theorem scaleTransform_ext {G K : RatFunc ℂ} (c : ℝ)
    (h : ∀ z : ℂ, c < z.re → scaleTransform T τ G z = scaleTransform T τ K z) : G = K :=
  factor_ext c fun z hz => mul_right_cancel₀ (T.deltaExp_ne_zero _ _ _) (h z hz)

/-- Two parametrizations of the same family give a bijection between their ranges. -/
private def link {S A B : Type*} {p : S → A} {q : S → B} (hp : Function.Injective p)
    (hq : Function.Injective q) : range p ≃ range q :=
  (Equiv.ofInjective p hp).symm.trans (Equiv.ofInjective q hq)

private theorem link_apply {S A B : Type*} {p : S → A} {q : S → B} (hp : Function.Injective p)
    (hq : Function.Injective q) (s : S) : link hp hq ⟨p s, s, rfl⟩ = ⟨q s, s, rfl⟩ := by
  have : (Equiv.ofInjective p hp).symm ⟨p s, s, rfl⟩ = s := Equiv.ofInjective_symm_apply hp s
  simp only [link, Equiv.trans_apply, this]
  rfl

/-- The upper left corner of Figure 3. -/
abbrev RealSignals (T : TimeScale) (τ : ℝ) := range fun G : Factor T => realSignal τ G
/-- The space 𝒞 in Figure 3. -/
abbrev RealTransforms (T : TimeScale) (τ : ℝ) := range fun G : Factor T => realTransform τ G
/-- The lower left corner of Figure 3. -/
abbrev ScaleSignals (T : TimeScale) (τ : ℝ) := range fun G : Factor T => scaleSignal T τ G
/-- The space 𝒟 in Figure 3. -/
abbrev ScaleTransforms (T : TimeScale) (τ : ℝ) := range fun G : Factor T => scaleTransform T τ G

/-- **Figure 3** for a fixed delay τ ∈ T. All four arrows are bijections. The horizontal
ones are the Laplace integrals, γ replaces e^{-zτ} by e_{⊖z}(τ,0), and θ replaces e^{zt}
by e_z(t,0) in the residue sums. The square commutes, and the inverse transform on T is
θ ∘ L_ℝ⁻¹ ∘ γ⁻¹. -/
theorem figure_3 (h₀ : (0:ℝ) ∈ T) (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t)
    (hu : ∀ t ∈ T, T.μ t ≤ H) (hτ : τ ∈ T) (hτ₀ : 0 ≤ τ) :
    ∃ (LR : RealSignals T τ ≃ RealTransforms T τ) (LT : ScaleSignals T τ ≃ ScaleTransforms T τ)
      (θ : RealSignals T τ ≃ ScaleSignals T τ) (γ : RealTransforms T τ ≃ ScaleTransforms T τ),
      (∀ f, ∃ c : ℝ, ∀ z : ℂ, c < z.re →
        IntegrableOn (fun t : ℝ => f.1 t * Complex.exp (-z*t)) (Ioi 0) ∧
        ∫ t in Ioi (0:ℝ), f.1 t * Complex.exp (-z*t) = (LR f).1 z) ∧
      (∀ f, ∃ c : ℝ, ∀ z : ℂ, c < z.re →
        z ∈ convergenceDomain T f.1 ∧ laplaceIntegral T f.1 z = (LT f).1 z) ∧
      (∀ G : Factor T, (γ ⟨realTransform τ G, G, rfl⟩).1 = scaleTransform T τ G) ∧
      (∀ G : Factor T, (θ ⟨realSignal τ G, G, rfl⟩).1 = scaleSignal T τ G) ∧
      (∀ f, LT (θ f) = γ (LR f)) ∧
      (∀ F, LT.symm F = θ (LR.symm (γ.symm F))) := by
  have iRT : Function.Injective fun G : Factor T => realTransform τ G := fun G K h =>
    Subtype.ext (realTransform_ext 0 fun z _ => congrFun h z)
  have iST : Function.Injective fun G : Factor T => scaleTransform T τ G := fun G K h =>
    Subtype.ext (scaleTransform_ext 0 fun z _ => congrFun h z)
  have iRS : Function.Injective fun G : Factor T => realSignal τ G := fun G K h => by
    have h : realSignal τ G.1 = realSignal τ K.1 := h
    refine Subtype.ext (realTransform_ext (τ := τ) (max (poleBound G) (poleBound K)) fun z hz => ?_)
    rw [← (realSignal_transform hτ₀ G.2.1 ((le_max_left _ _).trans_lt hz)).2,
      ← (realSignal_transform hτ₀ K.2.1 ((le_max_right _ _).trans_lt hz)).2, h]
  have iSS : Function.Injective fun G : Factor T => scaleSignal T τ G := fun G K h => by
    have h : scaleSignal T τ G.1 = scaleSignal T τ K.1 := h
    refine Subtype.ext (scaleTransform_ext (T := T) (τ := τ) (max (poleBound G) (poleBound K)) fun z hz => ?_)
    rw [← (scaleSignal_transform h₀ hd hl hu hτ hτ₀ G.2 ((le_max_left _ _).trans_lt hz)).2,
      ← (scaleSignal_transform h₀ hd hl hu hτ hτ₀ K.2 ((le_max_right _ _).trans_lt hz)).2, h]
  have square (f) : link iSS iST (link iRS iSS f) = link iRT iST (link iRS iRT f) := by
    obtain ⟨_, G, rfl⟩ := f
    simp only [link_apply]
  refine ⟨link iRS iRT, link iSS iST, link iRS iSS, link iRT iST, ?_, ?_, ?_, ?_, square, ?_⟩
  · rintro ⟨_, G, rfl⟩
    refine ⟨poleBound G, fun z hz => ?_⟩
    rw [link_apply]
    exact realSignal_transform hτ₀ G.2.1 hz
  · rintro ⟨_, G, rfl⟩
    refine ⟨poleBound G, fun z hz => ?_⟩
    rw [link_apply]
    exact scaleSignal_transform h₀ hd hl hu hτ hτ₀ G.2 hz
  · intro G; rw [link_apply]
  · intro G; rw [link_apply]
  · intro F
    rw [Equiv.symm_apply_eq, square]
    simp

/-! ### Figure 4 -/

/-- The functional aδ₀+f on ℝ. -/
def realPair (a : ℂ) (f g : ℝ → ℂ) : ℂ := a * g 0 + ∫ t in Ioi (0:ℝ), f t * g t

/-- The functionals aδ₀+f on ℝ with f from Figure 3 at τ = 0. -/
abbrev RealFunctionals (T : TimeScale) :=
  range fun p : ℂ × Factor T => realPair p.1 (realSignal 0 p.2)
/-- The functionals aδ₀+f on T with f from Figure 3 at τ = 0. -/
abbrev ScaleFunctionals (T : TimeScale) :=
  range fun p : ℂ × Factor T => FigureFour.pair T p.1 (scaleSignal T 0 p.2)
/-- Their common transforms a+F(z). -/
abbrev AtomTransforms (T : TimeScale) :=
  range fun (p : ℂ × Factor T) (z : ℂ) => p.1 + value p.2 z

private theorem value_tendsto {G : RatFunc ℂ} (hG : G.num.degree < G.denom.degree) :
    Tendsto (fun n : ℕ => value G n) atTop (𝓝 0) := by
  obtain ⟨E, _, hF⟩ := factor_expansion hG
  have lim : Tendsto (fun n : ℕ => ∑ i ∈ E.support, E i * ((n:ℂ)-i.1)⁻¹^(i.2+1)) atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := E.support)]
    refine tendsto_finsetSum _ fun i _ => ?_
    have h : Tendsto (fun n : ℕ => ((n:ℂ)-i.1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv₀_cobounded.comp ((tendsto_sub_const_cobounded i.1).comp
        tendsto_natCast_atTop_cobounded)
    simpa using (h.pow (i.2+1)).const_mul (E i)
  refine lim.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (poleBound G)] with n hn
  rw [hF n fun hm => (re_lt G (by simpa using hn) _ hm).false, FractionExpansion.value_sum]

private theorem atom_ext {a b : ℂ} {G K : Factor T} (c : ℝ)
    (h : ∀ z : ℂ, c < z.re → a + value G z = b + value K z) : (a, G) = (b, K) := by
  have hab : a = b := by
    have h1 := (value_tendsto G.2.1).const_add a
    have h2 := (value_tendsto K.2.1).const_add b
    rw [add_zero] at h1 h2
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop c] with n hn
    exact (h n (by simpa using hn)).symm
  subst hab
  exact Prod.ext rfl (Subtype.ext (factor_ext c fun z hz => add_left_cancel (h z hz)))

/-- The transform of aδ₀+f on ℝ is a+F(z). -/
theorem realPair_transform (a : ℂ) {G : RatFunc ℂ} (hG : G.num.degree < G.denom.degree)
    (hz : poleBound G < z.re) :
    realPair a (realSignal 0 G) (fun t => Complex.exp (-z*t)) = a + value G z := by
  rw [realPair, (realSignal_transform le_rfl hG hz).2]
  simp [realTransform]

/-- The transform of aδ₀+f on T is a+F(z). -/
theorem scalePair_transform (h₀ : (0:ℝ) ∈ T) (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t)
    (hu : ∀ t ∈ T, T.μ t ≤ H) (a : ℂ) {G : RatFunc ℂ} (hG : G ∈ Factor T)
    (hz : poleBound G < z.re) :
    FigureFour.pair T a (scaleSignal T 0 G) (FigureFour.kernelTest T z) = a + value G z := by
  rw [FigureFour.pair_kernel, (scaleSignal_transform h₀ hd hl hu h₀ le_rfl hG hz).2]
  simp [scaleTransform]

private theorem zero_mem_factor (T : TimeScale) : (0 : RatFunc ℂ) ∈ Factor T := by
  simp [Factor]

/-- **Figure 4** for the functionals aδ₀+f. The horizontal arrows, evaluation on e^{-zt}
and on e_{⊖z}(t,0), and the correspondence I are bijections. I fixes δ₀ and acts as θ on
the function part. The square commutes; both transforms equal a+F(z), so γ is the
identity here. -/
theorem figure_4 (h₀ : (0:ℝ) ∈ T) (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t)
    (hu : ∀ t ∈ T, T.μ t ≤ H) :
    ∃ (LR : RealFunctionals T ≃ AtomTransforms T) (LT : ScaleFunctionals T ≃ AtomTransforms T)
      (I : RealFunctionals T ≃ ScaleFunctionals T),
      (∀ φ, ∃ c : ℝ, ∀ z : ℂ, c < z.re → φ.1 (fun t => Complex.exp (-z*t)) = (LR φ).1 z) ∧
      (∀ φ, ∃ c : ℝ, ∀ z : ℂ, c < z.re → φ.1 (FigureFour.kernelTest T z) = (LT φ).1 z) ∧
      (∀ a (G : Factor T), (I ⟨realPair a (realSignal 0 G), (a, G), rfl⟩).1 =
        FigureFour.pair T a (scaleSignal T 0 G)) ∧
      (∃ δ : RealFunctionals T, (∀ g, δ.1 g = g 0) ∧ ∀ g, (I δ).1 g = g 0) ∧
      (∀ φ, LT (I φ) = LR φ) ∧
      (∀ F, LT.symm F = I (LR.symm F)) := by
  have iA : Function.Injective fun (p : ℂ × Factor T) (z : ℂ) => p.1 + value p.2 z :=
    fun p q h => atom_ext 0 fun z _ => congrFun h z
  have iR : Function.Injective fun p : ℂ × Factor T => realPair p.1 (realSignal 0 p.2) :=
    fun p q h => by
      have h : realPair p.1 (realSignal 0 p.2.1) = realPair q.1 (realSignal 0 q.2.1) := h
      refine atom_ext (max (poleBound p.2) (poleBound q.2)) fun z hz => ?_
      rw [← realPair_transform p.1 p.2.2.1 ((le_max_left _ _).trans_lt hz),
        ← realPair_transform q.1 q.2.2.1 ((le_max_right _ _).trans_lt hz), h]
  have iS : Function.Injective fun p : ℂ × Factor T =>
      FigureFour.pair T p.1 (scaleSignal T 0 p.2) := fun p q h => by
    have h : FigureFour.pair T p.1 (scaleSignal T 0 p.2.1) =
      FigureFour.pair T q.1 (scaleSignal T 0 q.2.1) := h
    refine atom_ext (max (poleBound p.2) (poleBound q.2)) fun z hz => ?_
    rw [← scalePair_transform h₀ hd hl hu p.1 p.2.2 ((le_max_left _ _).trans_lt hz),
      ← scalePair_transform h₀ hd hl hu q.1 q.2.2 ((le_max_right _ _).trans_lt hz), h]
  have square (φ) : link iS iA (link iR iS φ) = link iR iA φ := by
    obtain ⟨_, p, rfl⟩ := φ
    simp only [link_apply]
  refine ⟨link iR iA, link iS iA, link iR iS, ?_, ?_, ?_, ?_, square, ?_⟩
  · rintro ⟨_, p, rfl⟩
    refine ⟨poleBound p.2, fun z hz => ?_⟩
    rw [link_apply]
    exact realPair_transform p.1 p.2.2.1 hz
  · rintro ⟨_, p, rfl⟩
    refine ⟨poleBound p.2, fun z hz => ?_⟩
    rw [link_apply]
    exact scalePair_transform h₀ hd hl hu p.1 p.2.2 hz
  · intro a G
    rw [link_apply iR iS (a, G)]
  · refine ⟨⟨_, (1, ⟨0, zero_mem_factor T⟩), rfl⟩, fun g => ?_, fun g => ?_⟩
    · simp [realPair, realSignal]
    · rw [link_apply]
      simp [FigureFour.pair, scaleSignal, originDelta, diracAt]
  · intro F
    rw [Equiv.symm_apply_eq, square, Equiv.apply_symm_apply]

end
end LaplaceRevisited.AFTS
