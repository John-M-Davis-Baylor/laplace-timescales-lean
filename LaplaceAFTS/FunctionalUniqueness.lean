import LaplaceAFTS.OriginFunctional
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Figure 4. Separate uniqueness of an origin atom plus a type II regular
part from what testing arbitrary functionals on exponentials can determine. -/
namespace LaplaceRevisited.AFTS
open Set Filter Bornology MeasureTheory
open scoped Topology
noncomputable section

namespace FigureFour
variable {T : TimeScale} {d H c M : ℝ} {f : ℝ → ℂ} {a : ℂ}

/-- Pair the original test with the atom and its forward shift with the density.
For a growing density this action is used on tests with integrable product. -/
def pair (T : TimeScale) (a : ℂ) (f g : ℝ → ℂ) : ℂ :=
  a * originDelta g + ∫ t in Ici 0, f t * g (T.σ t) ∂T.deltaMeasure

/-- The natural linear domain of the integral pairing for a given density. -/
def tests (T : TimeScale) (f : ℝ → ℂ) : Submodule ℂ (ℝ → ℂ) where
  carrier := {g | IntegrableOn (fun t => f t * g (T.σ t)) (Ici 0) T.deltaMeasure}
  zero_mem' := by simp
  add_mem' := by
    intro g h hg hh
    have hs : IntegrableOn (fun t => f t * g (T.σ t) + f t * h (T.σ t))
        (Ici 0) T.deltaMeasure := Integrable.add hg hh
    simpa [mul_add] using hs
  smul_mem' := by
    intro c g hg
    simpa [IntegrableOn, mul_left_comm, smul_eq_mul] using Integrable.const_mul hg c

def densityFunctional (T : TimeScale) (a : ℂ) (f : ℝ → ℂ) : tests T f →ₗ[ℂ] ℂ where
  toFun g := pair T a f g
  map_add' g h := by
    change a * (g.val 0 + h.val 0) + (∫ t in Ici 0, f t * (g.val (T.σ t) + h.val (T.σ t)) ∂T.deltaMeasure) = _
    simp only [mul_add, integral_add g.property h.property, pair]
    change _ = a * g.val 0 + _ + (a * h.val 0 + _)
    ring
  map_smul' c g := by
    change a * (c * g.val 0) + (∫ t in Ici 0, f t * (c * g.val (T.σ t)) ∂T.deltaMeasure) =
      c * (a * g.val 0 + _)
    simp only [mul_left_comm (f _) c, integral_const_mul]
    ring

def kernelTest (T : TimeScale) (z : ℂ) (t : ℝ) :=
  T.deltaExp (T.circleMinus (fun _ => z)) t 0

theorem eventually_kernel_mem (hf : TypeIIData T f d H c M) :
    ∀ᶠ z in cobounded ℂ, kernelTest T z ∈ tests T f := by
  filter_upwards [eventually_hilger_exterior hf.d_pos c] with z hz
  exact (theorem_1_1 T hf.zero_mem f hf.d_pos hf.lower hf.upper hf.c_nonneg hf.M_nonneg
    hz hf.growth_bound).1

theorem pair_kernel (T : TimeScale) (a : ℂ) (f : ℝ → ℂ) (z : ℂ) :
    pair T a f (kernelTest T z) = a + laplaceIntegral T f z := by
  change a * T.deltaExp _ 0 0 + _ = _
  rw [T.deltaExp_self, mul_one]
  rfl

/-- Complex infinity identifies the atom; Theorem 1.5 identifies the density
at every nonnegative time-scale point. -/
theorem recover_atom_density (hf : TypeIIData T f d H c M)
    (h : ∀ᶠ z in cobounded ℂ, pair T a f (kernelTest T z) = 1) :
    a = 1 ∧ EqOn f (fun _ => 0) ((T : Set ℝ) ∩ Ici 0) := by
  simp only [pair_kernel] at h
  have lim := (tendsto_const_nhds (x := a) (f := cobounded ℂ)).add (theorem_1_2_at_infinity hf)
  rw [add_zero] at lim
  have ha : a = 1 := tendsto_nhds_unique (lim.congr' h) tendsto_const_nhds
  refine ⟨ha, ?_⟩
  have zeroData : TypeIIData T (fun _ => 0) d H c 0 :=
    ⟨hf.zero_mem, hf.d_pos, hf.lower, hf.upper, hf.c_nonneg, le_rfl, by simp⟩
  apply theorem_1_5_of_typeII hf zeroData
  filter_upwards [h] with z hz
  rw [ha] at hz
  simpa [laplaceIntegral, integrand] using add_left_cancel (show 1 + laplaceIntegral T f z = 1 + 0 by simpa using hz)

theorem pair_eq_origin (hf : TypeIIData T f d H c M)
    (h : ∀ᶠ z in cobounded ℂ, pair T a f (kernelTest T z) = 1) (g : ℝ → ℂ) :
    pair T a f g = originDelta g := by
  obtain ⟨rfl, ht⟩ := recover_atom_density hf h
  have ae := (ae_eq_iff_eqOn_nonnegative (fun t ht _ => hf.d_pos.trans_le (hf.lower t ht))).2 ht
  have van : (fun t => f t * g (T.σ t)) =ᵐ[T.deltaMeasure.restrict (Ici 0)] fun _ => 0 := by
    filter_upwards [ae] with t he
    simp [he]
  simp [pair, integral_congr_ae van]

theorem densityFunctional_eq_origin (hf : TypeIIData T f d H c M)
    (h : ∀ᶠ z in cobounded ℂ, pair T a f (kernelTest T z) = 1) :
    densityFunctional T a f = originDelta.comp (tests T f).subtype := by
  ext g
  exact pair_eq_origin hf h g

variable (T) (D : Set ℂ)
def kernelSpan := Submodule.span ℂ (kernelTest T '' D)

/-- Exactly the tests determined by kernel values in the algebraic dual.
Outside the span a nonzero annihilator changes the action on the chosen test. -/
theorem determined_iff_mem_span (g : ℝ → ℂ) :
    (∀ L : (ℝ → ℂ) →ₗ[ℂ] ℂ, (∀ z ∈ D, functionalTransform T L z = 1) →
      L g = originDelta g) ↔ g ∈ kernelSpan T D := by
  constructor
  · intro hall
    by_contra hg
    obtain ⟨A, hAg, hker⟩ := Submodule.exists_le_ker_of_notMem hg
    have h := hall (originDelta + A) (by
      intro z hz
      have hz' : A (kernelTest T z) = 0 := hker (Submodule.subset_span ⟨z, hz, rfl⟩)
      change originDelta (kernelTest T z) + A (kernelTest T z) = 1
      rw [hz', add_zero]
      exact originDelta_transform T z)
    apply hAg
    exact add_left_cancel (show originDelta g + A g = originDelta g + 0 by simpa using h)
  · intro hg L hL
    apply LinearMap.eqOn_span (s := kernelTest T '' D) (f := L) (g := originDelta) _ hg
    rintro _ ⟨z, hz, rfl⟩
    exact (hL z hz).trans (originDelta_transform T z).symm

/-- A dense-span argument for a specified topological test space. The kernel
family must belong to that space and the two functionals must be continuous. -/
theorem continuous_unique_of_dense {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (K : ℂ → E) (D : Set ℂ) (dense : Dense (Submodule.span ℂ (K '' D) : Set E))
    (L δ : E →L[ℂ] ℂ) (hL : ∀ z ∈ D, L (K z) = 1) (hδ : ∀ z ∈ D, δ (K z) = 1) :
    L = δ := by
  apply ContinuousLinearMap.ext_on dense
  rintro _ ⟨z, hz, rfl⟩
  exact (hL z hz).trans (hδ z hz).symm

/-- Even all regressive kernels fail to determine the unrestricted algebraic
dual of unilateral integer-grid tests. The witness differs on the origin
indicator. Its construction uses algebraic extension, with no continuity claim. -/
theorem integer_algebraic_nonunique :
    ∃ L : (ℕ → ℂ) →ₗ[ℂ] ℂ,
      (∀ z : ℂ, TimeScale.integers.IsRegressive (fun _ => z) →
        L (fun n => kernelTest TimeScale.integers z (node TimeScale.integers n)) = 1) ∧
      L (fun n => if n = 0 then 1 else 0) ≠ 1 := by
  let v (q : ℂ) (n : ℕ) := q ^ n
  have independent : LinearIndependent ℂ v := by
    rw [show v = (fun f : Multiplicative ℕ →* ℂ => (f : Multiplicative ℕ → ℂ)) ∘
      (powersHom ℂ) from funext fun _ => funext fun _ => rfl]
    exact (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp
      (powersHom ℂ) (powersHom ℂ).injective
  have outside := independent.notMem_span_image (s := {q : ℂ | q ≠ 0})
    (x := 0) (by simp)
  obtain ⟨A, hA, kerA⟩ := Submodule.exists_le_ker_of_notMem outside
  refine ⟨LinearMap.proj 0 + A, ?_, ?_⟩
  · intro z hz
    have hn : 1 + z ≠ 0 := by
      simpa [integer_mu integer_zero] using
        (TimeScale.Laplace.one_add_mu_mul_ne_zero_of_isRegressive hz integer_zero)
    have eqn (n : ℕ) : kernel (step TimeScale.integers) z n = v (1 + z)⁻¹ n := by
      induction n with
      | zero => simp [kernel, v]
      | succ n ih =>
        rw [kernel, ih, show step TimeScale.integers n = 1 from
          integer_mu (node_mem _ integer_zero n)]
        simp [v, pow_succ, div_eq_mul_inv]
    have eqK : (fun n => kernelTest TimeScale.integers z (node TimeScale.integers n)) =
        v (1 + z)⁻¹ := funext fun n =>
      (kernel_eq_deltaExp _ integer_zero hz n).symm.trans (eqn n)
    have hk : A (v (1 + z)⁻¹) = 0 :=
      kerA (Submodule.subset_span ⟨_, inv_ne_zero hn, rfl⟩)
    rw [eqK, LinearMap.add_apply, hk, add_zero]
    exact pow_zero _
  · have spike : (fun n : ℕ => if n = 0 then (1 : ℂ) else 0) = v 0 := by
      funext n
      cases n <;> simp [v]
    rw [spike, LinearMap.add_apply]
    change 1 + A (v 0) ≠ 1
    simpa using hA

end FigureFour
end
end LaplaceRevisited.AFTS
