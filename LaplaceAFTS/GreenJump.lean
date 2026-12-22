import LaplaceAFTS.Uniqueness
import TimeScales.SelfAdjoint.BVP

/-! Section 4. The second argument of `column` is the integration node s:
the paper writes this column G(t, σ(s)). The forcing is a unit delta mass at s. -/
namespace LaplaceRevisited.AFTS.Green
open TimeScale TimeScale.SelfAdjoint Set MeasureTheory Filter
open scoped Topology
noncomputable section

variable {T : TimeScale} {d : ℝ}

private theorem scattered (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t) {t : ℝ} (ht : t ∈ T) :
    T.IsRightScattered t := (T.isRightScattered_iff_mu_pos ht).2 (hd.trans_le (hl t ht))

private theorem discrete_diff (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t) (f : ℝ → ℝ)
    {t : ℝ} (ht : t ∈ T) : T.DeltaDifferentiableAt f t :=
  ⟨_, (T.hasDeltaDerivAt_iff_of_isRightScattered (scattered hd hl ht)).2
    ⟨discrete_cont hd hl f t ht, rfl⟩⟩

private theorem deriv (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t) (f : ℝ → ℝ)
    {t : ℝ} (ht : t ∈ T) : T.deltaDeriv f t = (f (T.σ t) - f t) / T.μ t := by
  have hs := scattered hd hl ht
  rw [((T.hasDeltaDerivAt_iff_of_isRightScattered hs).2
    ⟨discrete_cont hd hl f t ht, rfl⟩).deltaDeriv_eq (T.mem_kappa_of_isRightScattered hs),
    smul_eq_mul, div_eq_inv_mul]

def pulse (T : TimeScale) (s t : ℝ) : ℝ := if t = s then (T.μ s)⁻¹ else 0

/-- The half-open AFTS integral gives the source its unit normalization. -/
theorem pulse_integral {a b s : ℝ} (hs : T.IsRightScattered s) (has : a ≤ s)
    (hsb : s < b) (f : ℝ → ℝ) :
    T.deltaIntegral (fun t => f t * pulse T s t) a b = f s := by
  have heq : (fun t => f t * pulse T s t) =
      ({s} : Set ℝ).indicator (fun t => f t * (T.μ s)⁻¹) := by
    funext t
    by_cases h : t = s <;> simp [pulse, Set.indicator, h]
  have sub : ({s} : Set ℝ) ⊆ Ico a b := singleton_subset_iff.mpr ⟨has, hsb⟩
  rw [T.deltaIntegral_of_le _ (has.trans hsb.le), heq, setIntegral_indicator (measurableSet_singleton _),
    inter_eq_right.mpr sub, integral_singleton, measureReal_def, deltaMeasure_singleton_of_scattered hs,
    ENNReal.toReal_ofReal hs.mu_pos.le, smul_eq_mul]
  field_simp [hs.mu_pos.ne']

def column (T : TimeScale) (φ ψ : ℝ → ℝ) (c t s : ℝ) : ℝ :=
  if t ≤ s then φ t * ψ (T.σ s) / c else ψ t * φ (T.σ s) / c

private theorem operatorHyp {p q : ℝ → ℝ} (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t)
    (hp : ∀ t ∈ T, p t ≠ 0) : SelfAdjointHyp T p q :=
  let rd (f : ℝ → ℝ) : T.IsRdContinuous f := .of_continuousOn (discrete_cont hd hl f)
  ⟨rd _, rd _, hp, rd _⟩

/-- Construct both endpoint-normalized homogeneous solutions by AFTS initial
value existence. The right initial value is prescribed one jump before σ²(b). -/
theorem boundary_solutions {p q : ℝ → ℝ} {a b : ℝ}
    (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t) (hp : ∀ t ∈ T, p t ≠ 0)
    (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T) (α β γ δ : ℝ) :
    ∃ φ ψ, IsSolution T p q 0 φ ∧ φ a = β ∧ T.deltaDeriv φ a = α ∧
      IsSolution T p q 0 ψ ∧ ψ (T.σ (T.σ b)) = δ ∧ T.deltaDeriv ψ (T.σ b) = -γ := by
  have hyp := operatorHyp (q := q) hd hl hp
  have hr : T.IsRdContinuous (0 : ℝ → ℝ) := isRdContinuous_const T 0
  obtain ⟨φ, hφ, hφa, hφd⟩ := exists_isSolution hyp hr ha β α
  obtain ⟨ψ, hψ, hψa, hψd⟩ := exists_isSolution hyp hr hb.2 (δ + T.μ (T.σ b) * γ) (-γ)
  refine ⟨φ, ψ, hφ, hφa, hφd, hψ, ?_, hψd⟩
  have e := (hψ.1.1 _ hb.2).hasDeltaDerivAt.apply_sigma (T.sigma_mem hb.1.1)
  rw [smul_eq_mul, hψa, hψd] at e
  rw [e]
  ring

/-- The second argument of G is the integration node; F is the actual
right-hand side of the equation. In the paper F(s) = h(σ(s)). -/
def greenIntegral (T : TimeScale) (G : ℝ → ℝ → ℝ) (a b : ℝ) (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  T.deltaIntegral (fun s => G t s * F s) a (T.σ b)

/-- Transfer the AFTS Green representation from its global solution witness
to the integral itself, including the derivatives at both boundaries. -/
theorem integral_solves {p q : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {a b α β γ δ : ℝ}
    (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t) (ha : a ∈ T) (hb : b ∈ kappa2 T) (hab : a ≤ b)
    (hG : IsGreenFunction T p q a b (bcLeft T α β a) (bcRight T γ δ b) G) (F : ℝ → ℝ) :
    let u := greenIntegral T G a b F
    bcLeft T α β a u = 0 ∧ bcRight T γ δ b u = 0 ∧ IsSolutionOn T p q F u a b := by
  let u := greenIntegral T G a b F
  have hbT := hb.1.1
  have hσb := T.sigma_mem hbT
  obtain ⟨w, hw, hleft, hright, hrep⟩ := hG F (.of_continuousOn (discrete_cont hd hl _))
  have values (r : ℝ) (hr : r ∈ T) (har : a ≤ r) (hrb : r ≤ T.σ (T.σ b)) : u r = w r :=
    (hrep r hr har hrb).symm
  have derivs (r : ℝ) (hr : r ∈ T) (har : a ≤ r) (hrb : r ≤ T.σ b) :
      T.deltaDeriv u r = T.deltaDeriv w r := by
    rw [deriv hd hl _ hr, deriv hd hl w hr,
      values r hr har (hrb.trans (T.le_sigma _)),
      values _ (T.sigma_mem hr) (har.trans (T.le_sigma r)) (T.sigma_mono hσb hrb)]
  have hab' := hab.trans (T.le_sigma b)
  change bcLeft T α β a u = 0 ∧ bcRight T γ δ b u = 0 ∧ IsSolutionOn T p q F u a b
  constructor
  · simpa only [bcLeft, values a ha le_rfl (hab'.trans (T.le_sigma _)),
      derivs a ha le_rfl hab'] using (show bcLeft T α β a w = 0 from hleft)
  constructor
  · simpa only [bcRight, values _ (T.sigma_mem hσb) (hab'.trans (T.le_sigma _)) le_rfl,
      derivs _ hσb hab' le_rfl] using hright
  · refine ⟨fun t ht _ _ => discrete_diff hd hl _ ht, ?_⟩
    intro t ht hat htb
    refine ⟨discrete_diff hd hl _ ht, ?_⟩
    have hσ := T.sigma_mem ht
    have hlo := hat.trans (T.le_sigma t)
    have hhi := T.sigma_mono hbT htb
    have eqL : L T p q u t = L T p q w t := by
      unfold L
      rw [deriv hd hl _ ht, deriv hd hl (quasiDeriv T p w) ht]
      simp only [quasiDeriv, derivs t ht hat (htb.trans (T.le_sigma b)),
        derivs _ hσ hlo hhi, values _ hσ hlo (hhi.trans (T.le_sigma _))]
    exact eqL.trans (hw.2 t (mem_kappa2_of_le ht hb htb))

private theorem column_of_green {p q : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {a b α β γ δ s : ℝ} (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t)
    (ha : a ∈ T) (hb : b ∈ kappa2 T) (hs : s ∈ T) (has : a ≤ s) (hsb : s ≤ b)
    (hG : IsGreenFunction T p q a b (bcLeft T α β a) (bcRight T γ δ b) G) :
    bcLeft T α β a (fun r => G r s) = 0 ∧ bcRight T γ δ b (fun r => G r s) = 0 ∧
    ∀ t ∈ T, a ≤ t → t ≤ b → L T p q (fun r => G r s) t = pulse T s t := by
  have eqn : greenIntegral T G a b (pulse T s) = fun r => G r s :=
    funext fun r => pulse_integral (scattered hd hl hs) has
      (hsb.trans_lt (scattered hd hl hb.1.1).2) (G r)
  have h := integral_solves hd hl ha hb (has.trans hsb) hG (pulse T s)
  dsimp only at h
  rw [eqn] at h
  exact ⟨h.1, h.2.1, fun t ht hat htb => (h.2.2.2 t ht hat htb).2⟩

/-- Section 4 for homogeneous separated boundary data and a nonresonant
problem. The AFTS Green theorem supplies the nonzero weighted Wronskian. -/
theorem homogeneous_green_jump {p q φ ψ : ℝ → ℝ} {a b α β γ δ : ℝ}
    (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t) (hp : ∀ t ∈ T, p t ≠ 0)
    (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T) (hab : a ≤ b)
    (htriv : HasOnlyTrivialSolution T p q (bcLeft T α β a) (bcRight T γ δ b))
    (hφ : IsSolution T p q 0 φ) (hφa : φ a = β) (hφd : T.deltaDeriv φ a = α)
    (hψ : IsSolution T p q 0 ψ) (hψb : ψ (T.σ (T.σ b)) = δ)
    (hψd : T.deltaDeriv ψ (T.σ b) = -γ) :
    let c := lagrangeBracket T p φ ψ a
    c ≠ 0 ∧ ∀ s ∈ T, a ≤ s → s ≤ b →
      bcLeft T α β a (fun r => column T φ ψ c r s) = 0 ∧
      bcRight T γ δ b (fun r => column T φ ψ c r s) = 0 ∧
      ∀ t ∈ T, a ≤ t → t ≤ b → L T p q (fun r => column T φ ψ c r s) t = pulse T s t := by
  have hyp := operatorHyp (q := q) hd hl hp
  obtain ⟨hc, hG⟩ := isGreenFunction_phi_psi hyp ha hb hab htriv hφ hφa hφd hψ hψb hψd
  exact ⟨hc, fun s hs has hsb => column_of_green hd hl ha.1 hb hs has hsb hG⟩

/-- In the paper's notation this reads G(σ(t), σ(s)) = G(σ(s), σ(t)). -/
theorem shifted_symmetry {φ ψ : ℝ → ℝ} (c : ℝ) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    column T φ ψ c (T.σ t) s = column T φ ψ c (T.σ s) t :=
  green_symm c hs ht

/-- The precise kernel to which the homogeneous and lifted integral theorems apply. -/
theorem paper_isGreen {p q φ ψ : ℝ → ℝ} {a b α β γ δ : ℝ}
    (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t) (hp : ∀ t ∈ T, p t ≠ 0)
    (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T) (hab : a ≤ b)
    (htriv : HasOnlyTrivialSolution T p q (bcLeft T α β a) (bcRight T γ δ b))
    (hφ : IsSolution T p q 0 φ) (hφa : φ a = β) (hφd : T.deltaDeriv φ a = α)
    (hψ : IsSolution T p q 0 ψ) (hψb : ψ (T.σ (T.σ b)) = δ)
    (hψd : T.deltaDeriv ψ (T.σ b) = -γ) :
    IsGreenFunction T p q a b (bcLeft T α β a) (bcRight T γ δ b)
      (column T φ ψ (lagrangeBracket T p φ ψ a)) :=
  (isGreenFunction_phi_psi (operatorHyp hd hl hp) ha hb hab htriv hφ hφa hφd hψ hψb hψd).2

/-- On the separated grid every lift is in the domain of the operator. -/
private theorem discrete_domain (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t) (p x : ℝ → ℝ) :
    IsInD T p x :=
  ⟨fun _ ht => discrete_diff hd hl _ ht.1,
    (discrete_cont hd hl _).mono T.kappa_subset, fun _ ht => discrete_diff hd hl _ ht.1.1,
    ⟨_, .of_continuousOn (discrete_cont hd hl _), fun _ _ => rfl⟩⟩

/-- A lift exists for every pair of boundary values under nonresonance.
One choice even solves the homogeneous differential equation. -/
theorem lift_exists {p q : ℝ → ℝ} {a b α β γ δ : ℝ}
    (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t) (hp : ∀ t ∈ T, p t ≠ 0)
    (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T) (hab : a ≤ b)
    (htriv : HasOnlyTrivialSolution T p q (bcLeft T α β a) (bcRight T γ δ b)) (A B : ℝ) :
    ∃ v, IsSolution T p q 0 v ∧ bcLeft T α β a v = A ∧ bcRight T γ δ b v = B := by
  obtain ⟨v, hv, hA, hB, _⟩ := bvp_existsUnique (operatorHyp hd hl hp)
    (isRdContinuous_const T (0 : ℝ)) ha hb hab htriv A B
  exact ⟨v, hv, hA, hB⟩

/-- For any lift v of the prescribed boundary values, integrate the residual
h(σ(s)) - Lv(s). The resulting formula is the unique solution on [a, σ²(b)]. -/
theorem lifted_green_solves {p q v : ℝ → ℝ} {a b α β γ δ A B : ℝ} {G : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t) (hp : ∀ t ∈ T, p t ≠ 0)
    (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T) (hab : a ≤ b)
    (htriv : HasOnlyTrivialSolution T p q (bcLeft T α β a) (bcRight T γ δ b))
    (hG : IsGreenFunction T p q a b (bcLeft T α β a) (bcRight T γ δ b) G)
    (hA : bcLeft T α β a v = A) (hB : bcRight T γ δ b v = B) (h : ℝ → ℝ) :
    let F := fun t => h (T.σ t)
    let x := fun t => v t + greenIntegral T G a b (fun s => F s - L T p q v s) t
    IsSolutionOn T p q F x a b ∧ bcLeft T α β a x = A ∧ bcRight T γ δ b x = B ∧
      ∀ y, IsSolutionOn T p q F y a b → bcLeft T α β a y = A → bcRight T γ δ b y = B →
        ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → y t = x t := by
  let F := fun t => h (T.σ t)
  let u := greenIntegral T G a b (fun s => F s - L T p q v s)
  let x := fun t => v t + u t
  obtain ⟨huA, huB, hu⟩ := integral_solves hd hl ha.1 hb hab hG (fun s => F s - L T p q v s)
  change bcLeft T α β a u = 0 at huA
  change bcRight T γ δ b u = 0 at huB
  have dadd {t : ℝ} (ht : t ∈ T) : T.deltaDeriv x t = T.deltaDeriv v t + T.deltaDeriv u t := by
    rw [deriv hd hl x ht, deriv hd hl v ht, deriv hd hl u ht]
    dsimp [x]; ring
  have left : bcLeft T α β a x = A := by
    unfold bcLeft at hA huA ⊢
    rw [dadd ha.1]
    change α * (v a + u a) - _ = A
    linear_combination hA + huA
  have right : bcRight T γ δ b x = B := by
    unfold bcRight at hB huB ⊢
    rw [dadd hb.2.1]
    change γ * (v _ + u _) + _ = B
    linear_combination hB + huB
  have sol : IsSolutionOn T p q F x a b := by
    refine ⟨fun t ht _ _ => discrete_diff hd hl _ ht, fun t ht hat htb => ⟨discrete_diff hd hl _ ht, ?_⟩⟩
    have add := L_linear_comb (q := q) (discrete_domain hd hl p v) (discrete_domain hd hl p u)
      1 1 (mem_kappa2_of_le ht hb htb)
    have he : L T p q x t = L T p q v t + L T p q u t := by simpa [x] using add
    rw [he, (hu.2 t ht hat htb).2]
    ring
  refine ⟨sol, left, right, ?_⟩
  obtain ⟨w, _, _, _, uniq⟩ := bvp_existsUnique (operatorHyp hd hl hp)
    (IsRdContinuous.of_continuousOn (discrete_cont hd hl F)) ha hb hab htriv A B
  intro y hy hyA hyB t ht hat htb
  exact (uniq y hy hyA hyB t ht hat htb).trans (uniq x sol left right t ht hat htb).symm

/-- The multiple of `ψ` and `φ` that carries the boundary data `A, B`. -/
theorem boundary_term {p q φ ψ : ℝ → ℝ} {a b α β γ δ : ℝ} (hyp : SelfAdjointHyp T p q) (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T)
    (hc : lagrangeBracket T p φ ψ a ≠ 0)
    (hφ : IsSolution T p q 0 φ) (hφa : φ a = β) (hφd : T.deltaDeriv φ a = α)
    (hψ : IsSolution T p q 0 ψ) (hψb : ψ (T.σ (T.σ b)) = δ)
    (hψd : T.deltaDeriv ψ (T.σ b) = -γ) (A B : ℝ) :
    let v : ℝ → ℝ := fun t ↦
      -(A * p a * ψ t + B * p (T.σ b) * φ t) / lagrangeBracket T p φ ψ a
    IsSolution T p q 0 v ∧ bcLeft T α β a v = A ∧ bcRight T γ δ b v = B := by
  intro v
  set c := lagrangeBracket T p φ ψ a with hcdef
  have hv : v = fun t ↦ (-(A * p a) / c) * ψ t + (-(B * p (T.σ b)) / c) * φ t := by
    funext t; simp only [v]; ring
  have hd : ∀ t ∈ T.kappa, T.deltaDeriv v t =
      (-(A * p a) / c) * T.deltaDeriv ψ t + (-(B * p (T.σ b)) / c) * T.deltaDeriv φ t := by
    intro t ht
    rw [hv]
    exact (hasDeltaDerivAt_linear_comb (hψ.1.1 t ht) (hφ.1.1 t ht) _ _).deltaDeriv_eq ht
  have h1 : c = p a * (β * T.deltaDeriv ψ a - α * ψ a) := by
    rw [hcdef, lagrangeBracket, TimeScale.SelfAdjoint.wronskian, hφa, hφd]
  have h2 : c = p (T.σ b) * (φ (T.σ (T.σ b)) * -γ - T.deltaDeriv φ (T.σ b) * δ) := by
    rw [hcdef, ← lagrangeBracket_const hyp hφ hψ ha hb.2, lagrangeBracket,
      wronskian_eq_sigma hb.2 (hφ.1.1 _ hb.2) (hψ.1.1 _ hb.2), hψb, hψd]
  refine ⟨hv ▸ hψ.linear_comb hφ _ _, ?_, ?_⟩
  · rw [bcLeft, hd a ha, hv]
    simp only [hφa, hφd]
    field_simp
    rw [h1]
    ring
  · rw [bcRight, hd _ hb.2, hv]
    simp only [hψb, hψd]
    field_simp
    rw [h2]
    ring

/-- Section 4 for prescribed boundary values: the solution is
x(t) = -(A p(a) ψ(t) + B p(σ(b)) φ(t))/c + ∫ G(t, σ(s)) h(σ(s)) Δs. -/
theorem green_formula {p q φ ψ : ℝ → ℝ} {a b α β γ δ : ℝ}
    (hd : 0 < d) (hl : ∀ t ∈ T, d ≤ T.μ t) (hp : ∀ t ∈ T, p t ≠ 0)
    (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T) (hab : a ≤ b)
    (htriv : HasOnlyTrivialSolution T p q (bcLeft T α β a) (bcRight T γ δ b))
    (hφ : IsSolution T p q 0 φ) (hφa : φ a = β) (hφd : T.deltaDeriv φ a = α)
    (hψ : IsSolution T p q 0 ψ) (hψb : ψ (T.σ (T.σ b)) = δ)
    (hψd : T.deltaDeriv ψ (T.σ b) = -γ) (A B : ℝ) (h : ℝ → ℝ) :
    let c := lagrangeBracket T p φ ψ a
    let F := fun t => h (T.σ t)
    let x := fun t => -(A * p a * ψ t + B * p (T.σ b) * φ t) / c +
      greenIntegral T (column T φ ψ c) a b F t
    IsSolutionOn T p q F x a b ∧ bcLeft T α β a x = A ∧ bcRight T γ δ b x = B ∧
      ∀ y, IsSolutionOn T p q F y a b → bcLeft T α β a y = A → bcRight T γ δ b y = B →
        ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → y t = x t := by
  intro c F x
  have hyp := operatorHyp (q := q) hd hl hp
  obtain ⟨hc, hG⟩ := isGreenFunction_phi_psi hyp ha hb hab htriv hφ hφa hφd hψ hψb hψd
  obtain ⟨hv, hvA, hvB⟩ := boundary_term hyp ha hb hc hφ hφa hφd hψ hψb hψd A B
  have key := lifted_green_solves hd hl hp ha hb hab htriv hG hvA hvB h
  have hx : x = fun t => -(A * p a * ψ t + B * p (T.σ b) * φ t) / c +
      greenIntegral T (column T φ ψ c) a b (fun s => F s -
        L T p q (fun t => -(A * p a * ψ t + B * p (T.σ b) * φ t) / c) s) t := by
    funext t
    refine congrArg (fun r => -(A * p a * ψ t + B * p (T.σ b) * φ t) / c + r)
      (deltaIntegral_congr_Ico (hab.trans (T.le_sigma b)) fun s hs _ hsb => ?_)
    have hsb' : s ≤ b := by
      by_contra hlt
      exact absurd (T.sigma_le_of_lt hs (not_le.mp hlt)) (not_le.mpr hsb)
    have h0 : L T p q (fun t => -(A * p a * ψ t + B * p (T.σ b) * φ t) / c) s = 0 :=
      hv.2 s (mem_kappa2_of_le hs hb hsb')
    change _ = column T φ ψ c t s * (F s - _)
    rw [h0, sub_zero]
  rw [hx]
  exact key

end
end LaplaceRevisited.AFTS.Green
