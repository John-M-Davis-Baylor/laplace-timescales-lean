import LaplaceAFTS.ConvolutionLaws
import LaplaceAFTS.OriginFunctional

namespace LaplaceRevisited.AFTS
open Filter Bornology Set FractionExpansion
noncomputable section

/-- A scalar multiple of the origin evaluation functional plus a regular signal
specified by its finite strictly proper partial fractions. -/
structure ImpulseSignal where
  atom : ℂ
  regular : FractionExpansion

namespace ImpulseSignal

def delta : ImpulseSignal := ⟨1, 0⟩

def convolve (x y : ImpulseSignal) : ImpulseSignal :=
  ⟨x.atom * y.atom,
   x.atom • y.regular + y.atom • x.regular + product x.regular y.regular⟩

@[simp] theorem delta_convolve (x : ImpulseSignal) : convolve delta x = x := by
  cases x
  simp [delta, convolve]

@[simp] theorem convolve_delta (x : ImpulseSignal) : convolve x delta = x := by
  cases x
  simp [delta, convolve]

/-- Pair the atom with the unshifted kernel and integrate the regular signal
with the usual AFTS Laplace kernel. -/
def transform (T : TimeScale) (x : ImpulseSignal) (z : ℂ) : ℂ :=
  x.atom * functionalTransform T originDelta z + laplaceIntegral T (signal T x.regular) z

variable {T : TimeScale} {d H : ℝ}
variable (h₀ : (0 : ℝ) ∈ T) (hd : 0 < d)
  (hl : ∀ t ∈ T, d ≤ T.μ t) (hu : ∀ t ∈ T, T.μ t ≤ H)
include h₀ hd hl hu

theorem transform_convolve (x y : ImpulseSignal) :
    ∀ᶠ z in cobounded ℂ, transform T (convolve x y) z = transform T x z * transform T y z := by
  filter_upwards [eventually_signal_transform h₀ hd hl hu (convolve x y).regular,
    eventually_signal_transform h₀ hd hl hu x.regular,
    eventually_signal_transform h₀ hd hl hu y.regular, product_value x.regular y.regular]
    with z hxy hx hy hp
  simp only [transform, originDelta_transform, mul_one]
  rw [hxy, hx, hy]
  simp only [convolve, map_add, map_smul, smul_eq_mul, hp]
  ring

/-- At every nonnegative point the regular component consists of the two
atom-signal terms and the actual Definition 2.2 delta integral. -/
theorem regular_convolve (x y : ImpulseSignal) {t : ℝ} (ht : t ∈ T) (ht₀ : 0 ≤ t) :
    signal T (convolve x y).regular t =
      x.atom * signal T y.regular t + y.atom * signal T x.regular t +
        FractionExpansion.convolve T (signal T x.regular) y.regular t := by
  rw [convolution_product_signal h₀ hd hl hu x.regular y.regular ⟨ht, ht₀⟩]
  obtain ⟨n, rfl⟩ := exists_node_eq h₀ hd hl ht ht₀
  let eval := Finsupp.linearCombination ℂ
    (fun i : ℂ × ℕ => residueSignal (step T) i.1 i.2 n)
  have sample (P : FractionExpansion) : signal T P (node T n) = eval P :=
    partialFractionInverse_node T _ _ _ _ h₀ hd hl n
  simp only [sample, convolve, map_add, map_smul, smul_eq_mul]

end ImpulseSignal
end
end LaplaceRevisited.AFTS
