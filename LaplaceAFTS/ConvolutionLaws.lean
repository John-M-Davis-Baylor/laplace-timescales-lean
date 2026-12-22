import LaplaceAFTS.FractionProduct
import LaplaceAFTS.Convolution
import LaplaceAFTS.Uniqueness

/-! The closing claim of Section 2 on the nonnegative part of an AFTS scale.
The right operand of Definition 2.2 is specified by its partial fractions. -/
namespace LaplaceRevisited.AFTS.FractionExpansion
open Filter Bornology Set
noncomputable section

abbrev signal (T : TimeScale) (P : FractionExpansion) :=
  partialFractionInverse T P.support Prod.fst P Prod.snd

abbrev convolve (T : TimeScale) (f : ℝ → ℂ) (Q : FractionExpansion) :=
  rationalConvolution T f Q.support Prod.fst Q Prod.snd

private def rate (P : FractionExpansion) : ℝ := 1 + ∑ i ∈ P.support, ‖i.1‖

private theorem rate_nonneg (P : FractionExpansion) : 0 ≤ rate P := by
  unfold rate; positivity

private theorem pole_bound (P : FractionExpansion) (i : ℂ × ℕ) (hi : i ∈ P.support) :
    ‖i.1‖+1 ≤ rate P := by
  have h := Finset.single_le_sum (f := fun j : ℂ × ℕ => ‖j.1‖)
    (fun j _ => norm_nonneg _) hi
  unfold rate; linarith

variable {T : TimeScale} {d H : ℝ}

/-- A signal of type II with the given transform at all sufficiently large frequencies. -/
private def Represents (f : ℝ → ℂ) (F : ℂ → ℂ) :=
  (∃ c M, TypeIIData T f d H c M) ∧ laplaceIntegral T f =ᶠ[cobounded ℂ] F

private theorem represents_signal (h₀ : (0:ℝ) ∈ T) (hd : 0 < d)
    (hl : ∀ t ∈ T, d ≤ T.μ t) (hu : ∀ t ∈ T, T.μ t ≤ H) (P : FractionExpansion) :
    Represents (T := T) (d := d) (H := H) (signal T P) (fun z => value z P) := by
  refine ⟨⟨rate P, ∑ i ∈ P.support, ‖P i‖, ?_⟩, ?_⟩
  · apply data_of_sample_bound h₀ hd hl hu (rate_nonneg P) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    intro n
    rw [signal,partialFractionInverse_node _ _ _ _ _ h₀ hd hl]
    exact partialFraction_bound _ _ _ _ (fun j => T.mu_nonneg _) (rate_nonneg P) (pole_bound P) n
  · filter_upwards [eventually_hilger_exterior hd (rate P)] with z hz
    exact theorem_1_4_rational T _ _ _ _ h₀ hd hl hu (rate_nonneg P) (pole_bound P) hz

/-- The AFTS integral realizes the rational value at all sufficiently large frequencies. -/
theorem eventually_signal_transform (h₀ : (0 : ℝ) ∈ T) (hd : 0 < d)
    (hl : ∀ t ∈ T, d ≤ T.μ t) (hu : ∀ t ∈ T, T.μ t ≤ H) (P : FractionExpansion) :
    laplaceIntegral T (signal T P) =ᶠ[cobounded ℂ] fun z => value z P :=
  (represents_signal h₀ hd hl hu P).2

private theorem represents_convolve {f : ℝ → ℂ} {G : ℂ → ℂ}
    (hf : Represents (T := T) (d := d) (H := H) f G) (P : FractionExpansion) :
    Represents (T := T) (d := d) (H := H) (convolve T f P) (fun z => G z * value z P) := by
  obtain ⟨⟨c,M,data⟩,germ⟩ := hf
  have right := represents_signal data.zero_mem data.d_pos data.lower data.upper P
  have law := fun {z : ℂ} (hz : 1+d*max c (rate P) < ‖1+(d:ℂ)*z‖) =>
    theorem_2_1_rational data P.support Prod.fst P Prod.snd (rate_nonneg P) (pole_bound P) hz
  have ext := eventually_hilger_exterior data.d_pos (max c (rate P))
  obtain ⟨w,hw⟩ := ext.exists
  have dom := (law hw).1
  have imp := hasLaplace_of_mem_convergenceDomain dom
  refine ⟨typeIIData_of_convergence data.zero_mem data.d_pos data.lower data.upper dom.1
    (samples_tendsto data.zero_mem data.d_pos data.lower imp.2), ?_⟩
  filter_upwards [ext,germ,right.2] with z hz h₁ h₂
  exact (law hz).2.trans (congrArg₂ (· * ·) h₁ h₂)

private theorem pointwise {f g : ℝ → ℂ} {F G : ℂ → ℂ}
    (hf : Represents (T := T) (d := d) (H := H) f F)
    (hg : Represents (T := T) (d := d) (H := H) g G) (h : F =ᶠ[cobounded ℂ] G) :
    EqOn f g ((T : Set ℝ) ∩ Ici 0) := by
  obtain ⟨⟨_,_,df⟩,h₁⟩ := hf
  obtain ⟨⟨_,_,dg⟩,h₂⟩ := hg
  exact theorem_1_5_of_typeII df dg (h₁.trans (h.trans h₂.symm))

/-- Closure: the actual AFTS convolution equals the inverse of the explicitly
expanded product, including when factors share a pole or a pole is nonregressive. -/
theorem convolution_product_signal (h₀ : (0:ℝ) ∈ T) (hd : 0 < d)
    (hl : ∀ t ∈ T, d ≤ T.μ t) (hu : ∀ t ∈ T, T.μ t ≤ H) (P Q : FractionExpansion) :
    EqOn (convolve T (signal T P) Q) (signal T (product P Q)) ((T : Set ℝ) ∩ Ici 0) :=
  pointwise (represents_convolve (represents_signal h₀ hd hl hu P) Q)
    (represents_signal h₀ hd hl hu (product P Q)) ((product_value P Q).mono fun _ h => h.symm)

theorem convolution_commutative (h₀ : (0:ℝ) ∈ T) (hd : 0 < d)
    (hl : ∀ t ∈ T, d ≤ T.μ t) (hu : ∀ t ∈ T, T.μ t ≤ H) (P Q : FractionExpansion) :
    EqOn (convolve T (signal T P) Q) (convolve T (signal T Q) P) ((T : Set ℝ) ∩ Ici 0) :=
  pointwise (represents_convolve (represents_signal h₀ hd hl hu P) Q)
    (represents_convolve (represents_signal h₀ hd hl hu Q) P) (.of_forall fun _ => mul_comm _ _)

/-- Any expansion representing the inner convolution on the nonnegative scale
may be used to delay it in the outer integral. -/
theorem convolution_associative_of_representation (h₀ : (0:ℝ) ∈ T) (hd : 0 < d)
    (hl : ∀ t ∈ T, d ≤ T.μ t) (hu : ∀ t ∈ T, T.μ t ≤ H) (P Q R S : FractionExpansion)
    (inner : EqOn (convolve T (signal T Q) R) (signal T S) ((T : Set ℝ) ∩ Ici 0)) :
    EqOn (convolve T (convolve T (signal T P) Q) R)
      (convolve T (signal T P) S) ((T : Set ℝ) ∩ Ici 0) := by
  have hg := represents_convolve (represents_signal h₀ hd hl hu Q) R
  have hS := represents_signal h₀ hd hl hu S
  obtain ⟨_,_,dg⟩ := hg.1
  obtain ⟨_,_,ds⟩ := hS.1
  have mono : Monotone (node T) := monotone_nat_of_le_succ fun n => T.le_sigma _
  have samples : convolve T (signal T Q) R ∘ node T = signal T S ∘ node T :=
    funext fun n => inner ⟨node_mem T h₀ n, mono (Nat.zero_le n)⟩
  have same := integral_eventually_eq_series dg
  rw [samples] at same
  have agree := hg.2.symm.trans (same.trans ((integral_eventually_eq_series ds).symm.trans hS.2))
  have hf := represents_signal h₀ hd hl hu P
  apply pointwise (represents_convolve (represents_convolve hf Q) R)
    (represents_convolve hf S)
  filter_upwards [agree] with z hz
  exact (mul_assoc _ _ _).trans (congrArg (value z P * ·) hz)

/-- The product construction always supplies a finite representation of g*h. -/
theorem convolution_associative (h₀ : (0:ℝ) ∈ T) (hd : 0 < d)
    (hl : ∀ t ∈ T, d ≤ T.μ t) (hu : ∀ t ∈ T, T.μ t ≤ H) (P Q R : FractionExpansion) :
    EqOn (convolve T (convolve T (signal T P) Q) R)
      (convolve T (signal T P) (product Q R)) ((T : Set ℝ) ∩ Ici 0) :=
  convolution_associative_of_representation h₀ hd hl hu P Q R (product Q R)
    (convolution_product_signal h₀ hd hl hu Q R)

end
end LaplaceRevisited.AFTS.FractionExpansion

