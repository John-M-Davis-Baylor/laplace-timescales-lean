import LaplaceAFTS.RationalDelay

/-! Example 2.1 for the regressive exponential with transform 1/(z-a). -/
namespace LaplaceRevisited.AFTS
noncomputable section

/-- The causal delay of the simple pole at a, with unit coefficient. -/
abbrev delayedExponential (T : TimeScale) (s : ℝ) (a : ℂ) :=
  delayedPartialFraction T s {()} (fun _ => a) (fun _ => 1) (fun _ => 0)

/-- The zero-order residue on the forward orbit is the AFTS exponential based at s. -/
theorem residueSignal_deltaExp {T : TimeScale} {s : ℝ} {a : ℂ}
    (hs : s ∈ T) (ha : T.IsRegressive (fun _ => a)) (n : ℕ) :
    residueSignal (stepFrom T s) a 0 n = T.deltaExp (fun _ => a) (T.σ^[n] s) s := by
  rw [residue_zero_order]
  simpa only [expansion_eval, add_zero] using
    expansion_eval_deltaExp_from hs a 0 (by simpa only [add_zero] using ha) n

theorem example_2_1_exponential {T : TimeScale} {τ t d : ℝ} {a : ℂ}
    (hτ : τ ∈ T) (ht : t ∈ T) (hd : 0 < d) (hl : ∀ u ∈ T, d ≤ T.μ u)
    (ha : T.IsRegressive (fun _ => a)) :
    delayedExponential T (T.σ τ) a t =
      if T.σ τ ≤ t then T.deltaExp (fun _ => a) t (T.σ τ) else 0 := by
  split_ifs with h
  · obtain ⟨n,rfl⟩ := reaches_from (T.sigma_mem hτ) ht h hd hl
    simp [delayedExponential, delayedPartialFraction_sample _ _ _ _ (T.sigma_mem hτ) hd hl,
      residueSignal_deltaExp (T.sigma_mem hτ) ha]
  · exact delayedPartialFraction_before _ _ _ _ (lt_of_not_ge h)

end
end LaplaceRevisited.AFTS

