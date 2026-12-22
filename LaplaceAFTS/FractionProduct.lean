import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Bornology.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace LaplaceRevisited.AFTS
open Filter Bornology
noncomputable section

/-- A finitely supported coefficient table. The key (a,k) denotes 1/(z-a)^(k+1). -/
abbrev FractionExpansion := (ℂ × ℕ) →₀ ℂ

namespace FractionExpansion
def value (z : ℂ) : FractionExpansion →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ (fun i : ℂ × ℕ => (z-i.1)⁻¹^(i.2+1))

theorem value_sum (P : FractionExpansion) (z : ℂ) :
    value z P = ∑ i ∈ P.support, P i * (z-i.1)⁻¹^(i.2+1) := rfl

private def atom (a : ℂ) (k : ℕ) : FractionExpansion := Finsupp.single (a,k) 1

private theorem atom_value (z a : ℂ) (k : ℕ) :
    value z (atom a k) = (z-a)⁻¹^(k+1) := by simp [value,atom]

/-- Multiplication of one Laurent term by a simple pole. Coincident poles
raise the order. For distinct poles the subtraction reduces the old order. -/
private def split (a b : ℂ) : ℕ → FractionExpansion
  | 0 => if a = b then atom a 1 else (a-b)⁻¹ • (atom a 0 - atom b 0)
  | k+1 => if a = b then atom a (k+2) else (a-b)⁻¹ • (atom a (k+1) - split a b k)

private theorem split_value (a b z : ℂ) (ha : z ≠ a) (hb : z ≠ b) (k : ℕ) :
    value z (split a b k) = (z-a)⁻¹^(k+1) * (z-b)⁻¹ := by
  by_cases h : a = b
  · subst b; cases k <;> simp [split,atom_value,pow_succ]
  have hd := sub_ne_zero.mpr h
  have step : (a-b)⁻¹ * ((z-a)⁻¹ - (z-b)⁻¹) = (z-a)⁻¹*(z-b)⁻¹ := by
    field_simp [hd,sub_ne_zero.mpr ha,sub_ne_zero.mpr hb]; ring
  induction k with
  | zero => simpa [split,h,atom_value] using step
  | succ k ih =>
    simp only [split,ite_eq_right h,map_smul,map_sub,smul_eq_mul,atom_value,ih]
    rw [pow_succ ((z-a)⁻¹) (k+1)]
    linear_combination ((z-a)⁻¹^(k+1)) * step

private def simple (b : ℂ) (P : FractionExpansion) : FractionExpansion :=
  P.sum fun i w => w • split i.1 b i.2

private theorem simple_value (b : ℂ) (P : FractionExpansion) :
    ∀ᶠ z in cobounded ℂ, value z (simple b P) = value z P * (z-b)⁻¹ := by
  filter_upwards [eventually_ne_cobounded b,
    P.support.eventually_all.mpr (fun i _ => eventually_ne_cobounded i.1)] with z hb ha
  rw [simple,Finsupp.sum,map_sum,value_sum P,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul,smul_eq_mul,split_value _ _ _ (ha i hi) hb,mul_assoc]

private def timesPower (P : FractionExpansion) (b : ℂ) : ℕ → FractionExpansion
  | 0 => simple b P
  | k+1 => simple b (timesPower P b k)

private theorem power_value (P : FractionExpansion) (b : ℂ) (k : ℕ) :
    ∀ᶠ z in cobounded ℂ, value z (timesPower P b k) = value z P * (z-b)⁻¹^(k+1) := by
  induction k with
  | zero => simpa [timesPower] using simple_value b P
  | succ k ih =>
    filter_upwards [simple_value b (timesPower P b k), ih] with z hz h
    rw [timesPower,hz,h,pow_succ _ (k+1),mul_assoc]

/-- An explicit finite partial-fraction expansion of the product. -/
def product (P Q : FractionExpansion) : FractionExpansion :=
  Q.sum fun i w => w • timesPower P i.1 i.2

@[simp] theorem product_zero_right (P : FractionExpansion) : product P 0 = 0 := by
  simp [product]

@[simp] theorem product_zero_left (Q : FractionExpansion) : product 0 Q = 0 := by
  have h (a : ℂ) (k : ℕ) : timesPower 0 a k = 0 := by
    induction k with
    | zero => simp [timesPower, simple]
    | succ k ih => simp [timesPower, ih, simple]
  simp [product, h, Finsupp.sum]

theorem product_value (P Q : FractionExpansion) :
    ∀ᶠ z in cobounded ℂ, value z (product P Q) = value z P * value z Q := by
  filter_upwards [Q.support.eventually_all.mpr (fun i _ => power_value P i.1 i.2)] with z hz
  rw [product,Finsupp.sum,map_sum,value_sum Q,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul,smul_eq_mul,hz i hi]; ring

end FractionExpansion
end
end LaplaceRevisited.AFTS

