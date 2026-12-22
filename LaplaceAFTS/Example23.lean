import LaplaceAFTS.Convolution
import LaplaceAFTS.IntegralTransform
import LaplaceAFTS.TrigDelay

/-! Example 2.3, p. 1303. The two double poles are ±iα. -/
namespace LaplaceRevisited.AFTS.Example23
open Finset
noncomputable section

abbrev E (T : TimeScale) (p : ℂ) (t : ℝ) := T.deltaExp (fun _ => p) t 0

/-- The left operand as printed in the paper. -/
def input (T : TimeScale) (a t : ℝ) : ℂ :=
  TimeScale.SecondOrder.sinΔ T (fun _ => (a:ℂ)) t 0 / (2*a) *
    T.deltaIntegral (fun u => 1/(1+((T.μ u:ℂ)*a)^2)) 0 t -
  TimeScale.SecondOrder.cosΔ T (fun _ => (a:ℂ)) t 0 / 2 *
    T.deltaIntegral (fun u => (T.μ u:ℂ)/(1+((T.μ u:ℂ)*a)^2)) 0 t

/-- Definition 2.2 with the unit-weight simple pole at β. -/
def output (T : TimeScale) (a b t : ℝ) : ℂ :=
  rationalConvolution T (input T a) {()} (fun _ => (b:ℂ)) (fun _ => 1) (fun _ => 0) t

/-- The printed right-hand side specialized to α = β = 1. -/
def printedAtOne (T : TimeScale) (t : ℝ) : ℂ :=
  (T.deltaIntegral (fun u => 2*(1-(T.μ u:ℂ))/(1+(T.μ u:ℂ)^2)) 0 t + 2)/8 *
    TimeScale.SecondOrder.cosΔ T (fun _ => 1) t 0 +
  (T.deltaIntegral (fun u => 2*(1+(T.μ u:ℂ))/(1+(T.μ u:ℂ)^2)) 0 t + 2)/8 *
    TimeScale.SecondOrder.sinΔ T (fun _ => 1) t 0 + E T 1 t / 4

theorem origin_mismatch (T : TimeScale) :
    output T 1 1 0 = 0 ∧ printedAtOne T 0 = 1/2 := by
  constructor
  · exact T.deltaIntegral_self _ _
  · norm_num [printedAtOne,TimeScale.SecondOrder.cosΔ,TimeScale.SecondOrder.sinΔ,E]

/-- The inverse of 1/(z-p)^2 for a regressive p. -/
def doublePole (T : TimeScale) (p : ℂ) (t : ℝ) :=
  E T p t * T.deltaIntegral (fun u => (1+(T.μ u:ℂ)*p)⁻¹) 0 t

/-- The inverse of 1/((z-p)^2 (z-b)), in simple and double poles. -/
def block (T : TimeScale) (p b : ℂ) (t : ℝ) :=
  doublePole T p t / (p-b) + (E T b t - E T p t)/(p-b)^2

private theorem split_pole (z p b : ℂ) (hp : z-p ≠ 0) (hb : z-b ≠ 0) (hd : p-b ≠ 0) :
    (z-p)⁻¹^2/(z-b) = (z-p)⁻¹^2/(p-b) + ((z-b)⁻¹-(z-p)⁻¹)/(p-b)^2 := by
  field_simp [hp,hb,hd]; ring

theorem fractions (z a b : ℂ) (ha : a ≠ 0) (hb : z-b ≠ 0)
    (hp : z-Complex.I*a ≠ 0) (hm : z+Complex.I*a ≠ 0)
    (dp : Complex.I*a-b ≠ 0) (dm : -(Complex.I*a)-b ≠ 0) :
    let p := Complex.I*a
    let B (q : ℂ) := (z-q)⁻¹^2/(q-b) + ((z-b)⁻¹-(z-q)⁻¹)/(q-b)^2
    z/((z^2+a^2)^2*(z-b)) = (B p - B (-p))/(4*p) := by
  dsimp only
  rw [← split_pole z _ b hp hb dp, ← split_pole z _ b (by simpa using hm) hb dm,
    div_mul_eq_div_div, sine_shadow_fraction z a ha hp hm]
  simp only [sub_neg_eq_add]; ring

variable {T : TimeScale} {a b : ℝ}

private theorem exp_node (h₀ : (0:ℝ) ∈ T) {p : ℂ}
    (hr : T.IsRegressive (fun _ => p)) (n : ℕ) :
    E T p (node T n) = exponential (step T) p n := by
  simpa only [expansion_eval, add_zero] using
    (expansion_eval_deltaExp T h₀ p 0 (by simpa using hr) n).symm

private theorem double_node (h₀ : (0:ℝ) ∈ T) {p : ℂ}
    (hr : T.IsRegressive (fun _ => p)) (n : ℕ) :
    doublePole T p (node T n) = residueSignal (step T) p 1 n := by
  rw [doublePole, exp_node h₀ hr, primitive_samples h₀, first_coefficient]
  · simp only [step, div_eq_mul_inv]
  · intro j
    simpa only [Complex.real_smul,step] using hr.one_add_mu_smul_ne_zero (node_mem T h₀ j)

private theorem input_node (h₀ : (0:ℝ) ∈ T) (ha : 0 < a) (n : ℕ) :
    let p := Complex.I*(a:ℂ)
    input T a (node T n) =
      (residueSignal (step T) p 1 n - residueSignal (step T) (-p) 1 n)/(4*p) := by
  obtain ⟨hp,hm⟩ := TimeScale.Laplace.isRegressive_I_mul_real (T := T) a
  unfold input TimeScale.SecondOrder.sinΔ TimeScale.SecondOrder.cosΔ
  rw [primitive_samples h₀, primitive_samples h₀]
  have ep := exp_node h₀ hp n
  have em := exp_node h₀ hm n
  unfold E at ep em
  rw [ep,em]
  convert (sine_shadow_time (step T) a ha n).symm using 1;
    simp [step,neg_mul,div_eq_mul_inv,pow_two,mul_assoc]

/-- Example 1.2: the displayed sine shadow has the transform of the classical
signal on a sufficient strict exterior for both double poles. -/
theorem example_1_2_transform (h₀ : (0 : ℝ) ∈ T) {d H : ℝ} (hd : 0 < d)
    (hl : ∀ u ∈ T, d ≤ T.μ u) (hu : ∀ u ∈ T, T.μ u ≤ H) (ha : 0 < a)
    {z : ℂ} (hz : 1+d*(a+1) < ‖1+(d:ℂ)*z‖) :
    z ∈ convergenceDomain T (input T a) ∧ laplaceIntegral T (input T a) z = z/(z^2+(a:ℂ)^2)^2 := by
  let p := Complex.I*(a:ℂ)
  have hp : ‖p‖ = a := by simp [p, Real.norm_eq_abs, abs_of_pos ha]
  have hc : 0 ≤ a+1 := by linarith
  have reg := regressive_of_domain T hd hl hc hz
  have pole (q : ℂ) (hq : ‖q‖ = a) := repeated_pole_transform (a := q) hd
    (fun n => hl _ (node_mem T h₀ n)) (fun n => hu _ (node_mem T h₀ n))
    (by rwa [hq]) (ne_pole_of_exterior hd (by rw [hq]) hz)
    (fun n => by simpa only [step, Complex.real_smul] using reg.one_add_mu_smul_ne_zero (node_mem T h₀ n)) 1
  have h := ((pole p hp).sub (pole (-p) (by simpa using hp))).mul_left (1/(4*p))
  have hs : HasSum (term (step T) z (input T a ∘ node T)) (z/(z^2+(a:ℂ)^2)^2) := by
    convert h using 1
    · funext n
      simp only [term, Function.comp_apply, input_node h₀ ha]
      dsimp only [p]; ring
    · have np : z ≠ p := ne_pole_of_exterior hd (by rw [hp]) hz
      have nm : z ≠ -p := ne_pole_of_exterior hd (by rw [norm_neg,hp]) hz
      simpa [p, sub_neg_eq_add, mul_assoc] using sine_shadow_fraction z (a:ℂ)
        (by exact_mod_cast ha.ne') (sub_ne_zero.mpr np) (sub_neg_eq_add z p ▸ sub_ne_zero.mpr nm)
  have bridge := integral_of_summable_terms T h₀ _ hd hl reg hs.summable.norm
  exact ⟨⟨reg, bridge.1⟩, bridge.2.1.symm.trans hs.tsum_eq⟩

private theorem output_sum (h₀ : (0:ℝ) ∈ T) {d : ℝ} (hd : 0 < d)
    (hl : ∀ u ∈ T, d ≤ T.μ u) (hb : T.IsRegressive (fun _ => (b:ℂ))) (n : ℕ) :
    output T a b (node T n) = ∑ j ∈ range n, (step T j:ℂ)*input T a (node T j)*
      T.deltaExp (fun _ => (b:ℂ)) (node T n) (node T (j+1)) := by
  rw [output, rationalConvolution_node T h₀, gridConvolution]
  apply sum_congr rfl
  intro j hj
  have mono : Monotone (node T) := monotone_nat_of_le_succ fun m => T.le_sigma _
  have he := example_2_1_exponential (node_mem T h₀ j) (node_mem T h₀ n) hd hl hb
  have active : T.σ (node T j) ≤ node T n := mono (Nat.succ_le_of_lt (mem_range.mp hj))
  rw [ite_eq_left active] at he
  exact congrArg (fun v => (step T j:ℂ)*input T a (node T j)*v) he

private theorem block_step (h₀ : (0:ℝ) ∈ T) {p q : ℂ}
    (hp : T.IsRegressive (fun _ => p)) (hq : T.IsRegressive (fun _ => q))
    (hne : p-q ≠ 0) (n : ℕ) :
    block T p q (node T (n+1)) = (1+(step T n:ℂ)*q)*block T p q (node T n) +
      (step T n:ℂ)*residueSignal (step T) p 1 n := by
  simp only [block,double_node h₀ hp,exp_node h₀ hp,exp_node h₀ hq]
  rw [residue_step, residue_zero_order]
  simp only [exponential]
  field_simp [hne]; ring

/-- Corrected pointwise formula for the paper's convolution on the nonnegative scale. -/
theorem corrected (h₀ : (0:ℝ) ∈ T) {d t : ℝ} (hd : 0 < d) (hl : ∀ u ∈ T, d ≤ T.μ u)
    (ha : 0 < a) (hb : T.IsRegressive (fun _ => (b:ℂ))) (ht : t ∈ T) (ht₀ : 0 ≤ t) :
    let p := Complex.I*(a:ℂ)
    output T a b t = (block T p b t - block T (-p) b t)/(4*p) := by
  let p := Complex.I*(a:ℂ)
  obtain ⟨hp,hm'⟩ := TimeScale.Laplace.isRegressive_I_mul_real (T := T) a
  have hm : T.IsRegressive (fun _ => -p) := by simpa [p] using hm'
  have neq : p-(b:ℂ) ≠ 0 ∧ -p-(b:ℂ) ≠ 0 := by
    constructor <;> intro h <;> have hh := congrArg Complex.im h <;>
      simp [p,Complex.mul_im] at hh <;> linarith
  obtain ⟨n,rfl⟩ := exists_node_eq h₀ hd hl ht ht₀
  clear ht ht₀
  change output T a b (node T n) = (block T p b _ - block T (-p) b _)/(4*p)
  induction n with
  | zero => simp [node,output,rationalConvolution,block,doublePole,E]
  | succ n ih =>
    rw [output_sum h₀ hd hl hb, Finset.sum_range_succ]
    have jump (j : ℕ) : T.deltaExp (fun _ => (b:ℂ)) (node T (n+1)) (node T (j+1)) =
        (1+(step T n:ℂ)*b)*T.deltaExp (fun _ => (b:ℂ)) (node T n) (node T (j+1)) := by
      rw [show node T (n+1) = T.σ (node T n) from rfl, T.deltaExp_sigma hb (node_mem T h₀ n) (node_mem T h₀ (j+1))]
      rfl
    simp only [T.deltaExp_self,mul_one]
    simp_rw [jump]
    conv_lhs => arg 1; rhs; ext j; rw [← mul_left_comm]
    rw [← Finset.mul_sum, ← output_sum h₀ hd hl hb, ih, input_node h₀ ha,
      block_step h₀ hp hb neq.1, block_step h₀ hm hb neq.2]
    dsimp only [p]
    ring

/-- Example 2.3 in the paper's own form, with the corrected coefficients of
cos and sin. The coefficient of the exponential is the printed one. -/
theorem corrected_trig (h₀ : (0:ℝ) ∈ T) {d t : ℝ} (hd : 0 < d) (hl : ∀ u ∈ T, d ≤ T.μ u)
    (ha : 0 < a) (hb : T.IsRegressive (fun _ => (b:ℂ))) (ht : t ∈ T) (ht₀ : 0 ≤ t) :
    output T a b t =
      -(1/(2*((a:ℂ)^2+b^2)) *
          T.deltaIntegral (fun u => (1-b*(T.μ u:ℂ))/(1+((T.μ u:ℂ)*a)^2)) 0 t +
        b/((a:ℂ)^2+b^2)^2) * TimeScale.SecondOrder.cosΔ T (fun _ => (a:ℂ)) t 0 -
      (1/(2*a*((a:ℂ)^2+b^2)) *
          T.deltaIntegral (fun u => (b+(a:ℂ)^2*(T.μ u:ℂ))/(1+((T.μ u:ℂ)*a)^2)) 0 t -
        ((a:ℂ)^2-b^2)/(2*a*((a:ℂ)^2+b^2)^2)) * TimeScale.SecondOrder.sinΔ T (fun _ => (a:ℂ)) t 0 +
      b/((a:ℂ)^2+b^2)^2 * E T b t := by
  rw [corrected h₀ hd hl ha hb ht ht₀]
  have den (u : ℝ) : (1:ℂ)+((T.μ u:ℂ)*a)^2 ≠ 0 := by
    have : (1:ℝ)+(T.μ u*a)^2 ≠ 0 := by positivity
    exact_mod_cast this
  let P := T.deltaIntegral (fun u => 1/(1+((T.μ u:ℂ)*a)^2)) 0 t
  let Q := T.deltaIntegral (fun u => (T.μ u:ℂ)/(1+((T.μ u:ℂ)*a)^2)) 0 t
  have lin (r s : ℂ) (f : ℝ → ℂ)
      (hf : ∀ u, f u = r*(1/(1+((T.μ u:ℂ)*a)^2)) + s*((T.μ u:ℂ)/(1+((T.μ u:ℂ)*a)^2))) :
      T.deltaIntegral f 0 t = r*P+s*Q := by
    obtain ⟨n,rfl⟩ := exists_node_eq h₀ hd hl ht ht₀
    simp only [P, Q, primitive_samples h₀, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [Function.comp_apply, hf]; ring
  have dbl (q : ℂ) (hq : q^2 = -(a:ℂ)^2) :
      T.deltaIntegral (fun u => (1+(T.μ u:ℂ)*q)⁻¹) 0 t = P - q*Q := by
    have e := lin 1 (-q) (fun u => (1+(T.μ u:ℂ)*q)⁻¹) fun u => by
      have f : (1+(T.μ u:ℂ)*q)*(1-(T.μ u:ℂ)*q) = 1+((T.μ u:ℂ)*a)^2 := by
        linear_combination -(T.μ u:ℂ)^2*hq
      have nz : 1+(T.μ u:ℂ)*q ≠ 0 := fun h => den u (by rw [← f, h, zero_mul])
      have inv : (1+(T.μ u:ℂ)*q)⁻¹ = (1-(T.μ u:ℂ)*q)/(1+((T.μ u:ℂ)*a)^2) := by
        rw [eq_div_iff (den u), ← f, inv_mul_cancel_left₀ nz]
      rw [inv]; ring
    rw [e]; ring
  have hcos := lin 1 (-(b:ℂ)) (fun u => (1-b*(T.μ u:ℂ))/(1+((T.μ u:ℂ)*a)^2)) fun u => by ring
  have hsin := lin b ((a:ℂ)^2) (fun u => (b+(a:ℂ)^2*(T.μ u:ℂ))/(1+((T.μ u:ℂ)*a)^2)) fun u => by ring
  have hI : Complex.I^2 = -1 := Complex.I_sq
  have h1 := dbl (Complex.I*a) (by rw [mul_pow, hI]; ring)
  have h2 := dbl (-(Complex.I*a)) (by rw [neg_sq, mul_pow, hI]; ring)
  have na : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have nD : (a:ℂ)^2+b^2 ≠ 0 := by
    have : a^2+b^2 ≠ 0 := by positivity
    exact_mod_cast this
  have fac : (Complex.I*a-b)*(-(Complex.I*a)-b) = (a:ℂ)^2+b^2 := by
    linear_combination -(a:ℂ)^2*hI
  have np : Complex.I*a-(b:ℂ) ≠ 0 := left_ne_zero_of_mul (fac ▸ nD)
  have nm : -(Complex.I*a)-(b:ℂ) ≠ 0 := right_ne_zero_of_mul (fac ▸ nD)
  have ip : (Complex.I*a-(b:ℂ))⁻¹ = (-(Complex.I*a)-b)/((a:ℂ)^2+b^2) := by
    rw [← fac]; field_simp
  have im : (-(Complex.I*a)-(b:ℂ))⁻¹ = (Complex.I*a-b)/((a:ℂ)^2+b^2) := by
    rw [← fac]; field_simp
  rw [hcos, hsin]
  have cosE : TimeScale.SecondOrder.cosΔ T (fun _ => (a:ℂ)) t 0 =
      (E T (Complex.I*a) t + E T (-(Complex.I*a)) t)/2 := by simp only [TimeScale.SecondOrder.cosΔ, neg_mul]
  have sinE : TimeScale.SecondOrder.sinΔ T (fun _ => (a:ℂ)) t 0 =
      (E T (Complex.I*a) t - E T (-(Complex.I*a)) t)/(2*Complex.I) := by
    simp only [TimeScale.SecondOrder.sinΔ, neg_mul]
  rw [cosE, sinE]
  simp only [block, doublePole, h1, h2, div_eq_mul_inv _ (Complex.I*(a:ℂ)-b),
    div_eq_mul_inv _ (-(Complex.I*(a:ℂ))-b), div_eq_mul_inv _ ((Complex.I*(a:ℂ)-b)^2),
    div_eq_mul_inv _ ((-(Complex.I*(a:ℂ))-b)^2), ← inv_pow, ip, im]
  generalize E T (Complex.I*a) t = X
  generalize E T (-(Complex.I*a)) t = Y
  generalize E T b t = V
  generalize (a:ℂ)^2+b^2 = D at nD
  have nI := Complex.I_ne_zero
  field_simp
  ring_nf
  simp only [show Complex.I^4 = 1 from Complex.I_pow_four, Complex.I_pow_three, Complex.I_sq]
  ring

end
end LaplaceRevisited.AFTS.Example23

