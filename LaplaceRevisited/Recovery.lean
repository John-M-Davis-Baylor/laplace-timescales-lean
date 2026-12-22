import LaplaceRevisited.Core
import Mathlib.Analysis.Normed.Group.Tannery

namespace LaplaceRevisited
noncomputable section
open Filter Finset
open scoped Topology

/-- Normalized transform zF(z) in the local coordinate w=1/z.
The recursion exposes the first sample and the transform of the tail. -/
def sample (μ : ℕ → ℝ) (w : ℂ) (f : ℕ → ℂ) : ℕ → ℂ
  | 0 => (μ 0:ℂ) / (w+μ 0) * f 0
  | n+1 => w/(w+μ 0) * sample (fun k => μ (k+1)) w (fun k => f (k+1)) n

def normalized (μ : ℕ → ℝ) (w : ℂ) (f : ℕ → ℂ) := ∑' n, sample μ w f n

theorem kernel_tail (μ : ℕ → ℝ) (z : ℂ) (n : ℕ) :
    kernel μ z (n+1) = (1+(μ 0:ℂ)*z)⁻¹ * kernel (fun k => μ (k+1)) z n := by
  induction n with
  | zero => simp [kernel]
  | succ n ih =>
    change kernel μ z (n+1) / _ = _ * (kernel (fun k => μ (k+1)) z n / _)
    rw [ih]
    ring

theorem sample_eq (μ : ℕ → ℝ) (f : ℕ → ℂ) {w : ℂ} (hw : w ≠ 0) (n : ℕ) :
    sample μ w f n = w⁻¹ * term μ w⁻¹ f n := by
  induction n generalizing μ f with
  | zero =>
    simp only [sample,term,kernel]
    by_cases h : w+μ 0 = 0
    · have ht : 1+(μ 0:ℂ)*w⁻¹=0 := by field_simp; linear_combination h
      simp [ht,h]
    · have ht : 1+(μ 0:ℂ)*w⁻¹≠0 := by field_simp; exact div_ne_zero h hw
      field_simp [h,hw,ht]
  | succ n ih =>
    rw [sample,ih]
    simp only [term,kernel_tail μ w⁻¹ (n+1)]
    have fac : (1+(μ 0:ℂ)*w⁻¹)⁻¹ = w/(w+μ 0) := by
      rw [show 1+(μ 0:ℂ)*w⁻¹=(w+μ 0)/w by field_simp,inv_div]
    rw [fac]
    ring

theorem normalized_eq (μ : ℕ → ℝ) (f : ℕ → ℂ) {w : ℂ} (hw : w ≠ 0) :
    normalized μ w f = w⁻¹ * transform μ w⁻¹ f := by
  simp [normalized,sample_eq μ f hw,transform,tsum_mul_left]

def ExpBound (f : ℕ → ℂ) := ∃ M A : ℝ, 0 ≤ M ∧ 1 ≤ A ∧ ∀ n, ‖f n‖ ≤ M*A^n

theorem expBound_tail {f : ℕ → ℂ} (h : ExpBound f) : ExpBound (fun n => f (n+1)) := by
  obtain ⟨M,A,hM,hA,h⟩ := h
  exact ⟨M*A,A,mul_nonneg hM (by linarith), hA, fun n => by
    simpa [pow_succ,mul_comm,mul_left_comm,mul_assoc] using h (n+1)⟩

theorem sample_domination {μ : ℕ → ℝ} {f : ℕ → ℂ} {d A M : ℝ}
    (hd : 0 < d) (hl : ∀ n, d ≤ μ n) (hA : 1 ≤ A) (hM : 0 ≤ M)
    (hf : ∀ n, ‖f n‖ ≤ M*A^n) {w : ℂ} (hw : ‖w‖ < d/(4*A)) (n : ℕ) :
    ‖sample μ w f n‖ ≤ (2*M)*(1/2:ℝ)^n := by
  have hA' : 0 < A := by linarith
  have small := (lt_div_iff₀ (by positivity : 0 < 4*A)).1 hw
  have lower (i : ℕ) : μ i ≤ ‖w+(μ i:ℂ)‖ + ‖w‖ := by
    have := norm_add_le (w+(μ i:ℂ)) (-w)
    simpa [add_right_comm,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hd.trans_le (hl i))] using this
  have half : 2*‖w‖ ≤ d := by nlinarith [mul_le_mul_of_nonneg_right hA (norm_nonneg w)]
  have den (i : ℕ) : 0 < ‖w+(μ i:ℂ)‖ := by linarith [lower i,hl i]
  have first (i : ℕ) : ‖(μ i:ℂ)/(w+μ i)‖ ≤ 2 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hd.trans_le (hl i)),div_le_iff₀ (den i)]
    linarith [lower i,hl i]
  have step (i : ℕ) : ‖w/(w+μ i)‖ ≤ 1/(2*A) := by
    rw [norm_div,div_le_div_iff₀ (den i) (by positivity)]
    nlinarith [lower i,hl i]
  induction n generalizing μ f M with
  | zero =>
    simp only [sample,norm_mul,pow_zero,mul_one]
    exact mul_le_mul (first 0) (by simpa using hf 0) (norm_nonneg _) (by norm_num)
  | succ n ih =>
    simp only [sample,norm_mul,pow_succ]
    have hb := ih (μ := fun k => μ (k+1)) (f := fun k => f (k+1)) (M := M*A)
      (fun k => hl (k+1)) (mul_nonneg hM hA'.le) (fun k => by
        simpa [pow_succ,mul_comm,mul_left_comm,mul_assoc] using hf (k+1))
    calc
      _ ≤ 1/(2*A) * ((2*(M*A))*(1/2:ℝ)^n) :=
        mul_le_mul (step 0) (hb (fun k => lower (k+1)) (fun k => den (k+1))
          (fun k => first (k+1)) (fun k => step (k+1))) (norm_nonneg _) (by positivity)
      _ = _ := by field_simp

theorem sample_continuous_zero (μ : ℕ → ℝ) (f : ℕ → ℂ) (hm : ∀ n, 0 < μ n) (n : ℕ) :
    ContinuousAt (fun w => sample μ w f n) 0 := by
  induction n generalizing μ f with
  | zero => simp only [sample]; fun_prop (disch := simpa using (hm 0).ne')
  | succ n ih =>
    simp only [sample]
    apply ContinuousAt.mul _ (ih _ _ (fun k => hm (k+1)))
    fun_prop (disch := simpa using (hm 0).ne')

theorem normalized_initial {μ : ℕ → ℝ} {f : ℕ → ℂ} {d : ℝ}
    (hd : 0 < d) (hl : ∀ n, d ≤ μ n) (hf : ExpBound f) :
    Tendsto (fun w => normalized μ w f) (𝓝 0) (𝓝 (f 0)) := by
  obtain ⟨M,A,hM,hA,h⟩ := hf
  have bound : ∀ᶠ w : ℂ in 𝓝 0, ∀ n, ‖sample μ w f n‖ ≤ (2*M)*(1/2:ℝ)^n := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (show 0 < d/(4*A) by positivity)] with w hw n
    exact sample_domination hd hl hA hM h (by simpa [Metric.mem_ball,dist_zero_right] using hw) n
  have hs := tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_left (2*M))
    (fun n => (sample_continuous_zero μ f (fun k => hd.trans_le (hl k)) n).tendsto) bound
  have atzero : (∑' n, sample μ 0 f n) = f 0 := by
    rw [tsum_eq_single 0]
    · simp [sample,show (μ 0:ℂ) ≠ 0 by exact_mod_cast (hd.trans_le (hl 0)).ne']
    · intro n hn
      cases n with
      | zero => contradiction
      | succ => simp [sample]
  exact atzero ▸ hs

theorem sample_summable_near {μ : ℕ → ℝ} {f : ℕ → ℂ} {d : ℝ}
    (hd : 0 < d) (hl : ∀ n, d ≤ μ n) (hf : ExpBound f) :
    ∀ᶠ w : ℂ in 𝓝 0, Summable (sample μ w f) := by
  obtain ⟨M,A,hM,hA,h⟩ := hf
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) (show 0 < d/(4*A) by positivity)] with w hw
  exact ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_left
    (2*M)).of_norm_bounded (sample_domination hd hl hA hM h (by simpa [Metric.mem_ball] using hw))

theorem normalized_peel (μ : ℕ → ℝ) (f : ℕ → ℂ) (w : ℂ) (h : Summable (sample μ w f)) :
    normalized μ w f = μ 0/(w+μ 0) * f 0 +
      w/(w+μ 0) * normalized (fun k => μ (k+1)) w (fun k => f (k+1)) := by
  unfold normalized
  rw [h.tsum_eq_zero_add]
  simp only [sample,tsum_mul_left]

/-- Equality at all sufficiently large complex frequencies determines every
sample, without invoking the regressive-pole residue formula. -/
theorem transform_unique {μ : ℕ → ℝ} {d : ℝ} {f g : ℕ → ℂ}
    (hd : 0 < d) (hl : ∀ n, d ≤ μ n) (hf : ExpBound f) (hg : ExpBound g)
    (h : ∀ᶠ w : ℂ in 𝓝[≠] 0, transform μ w⁻¹ f = transform μ w⁻¹ g) : f = g := by
  have he : ∀ᶠ w : ℂ in 𝓝[≠] 0, normalized μ w f = normalized μ w g := by
    filter_upwards [h,self_mem_nhdsWithin] with w hw hn
    rw [normalized_eq μ f hn,normalized_eq μ g hn,hw]
  clear h
  funext n
  induction n generalizing μ f g with
  | zero =>
    exact tendsto_nhds_unique_of_eventuallyEq ((normalized_initial hd hl hf).mono_left nhdsWithin_le_nhds)
      ((normalized_initial hd hl hg).mono_left nhdsWithin_le_nhds) he
  | succ n ih =>
    have h0 := tendsto_nhds_unique_of_eventuallyEq ((normalized_initial hd hl hf).mono_left nhdsWithin_le_nhds)
      ((normalized_initial hd hl hg).mono_left nhdsWithin_le_nhds) he
    apply ih (μ := fun k => μ (k+1)) (f := fun k => f (k+1)) (g := fun k => g (k+1))
      (fun k => hl (k+1)) (expBound_tail hf) (expBound_tail hg)
    have den : ∀ᶠ w : ℂ in 𝓝 0, w+(μ 0:ℂ) ≠ 0 := by
      apply (continuous_id.add continuous_const).continuousAt.eventually_ne
      simpa using (show (μ 0:ℂ) ≠ 0 by exact_mod_cast (hd.trans_le (hl 0)).ne')
    filter_upwards [he,self_mem_nhdsWithin,den.filter_mono nhdsWithin_le_nhds,
      (sample_summable_near hd hl hf).filter_mono nhdsWithin_le_nhds,
      (sample_summable_near hd hl hg).filter_mono nhdsWithin_le_nhds] with w eqw hw hn sf sg
    rw [normalized_peel μ f w sf, normalized_peel μ g w sg,h0] at eqw
    exact mul_left_cancel₀ (div_ne_zero hw hn) (add_left_cancel eqw)

theorem expBound_of_typeII {μ : ℕ → ℝ} {c M H : ℝ} {f : ℕ → ℂ}
    (hm : ∀ n, 0 ≤ μ n) (hu : ∀ n, μ n ≤ H) (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hf : ∀ n, ‖f n‖ ≤ M*growth μ c n) : ExpBound f := by
  have hH := (hm 0).trans (hu 0)
  refine ⟨M,1+H*c,hM,by nlinarith [mul_nonneg hH hc],fun n => (hf n).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hM
  induction n with
  | zero => simp [growth]
  | succ n ih =>
    rw [growth,pow_succ]
    exact mul_le_mul ih (by nlinarith [mul_le_mul_of_nonneg_right (hu n) hc])
      (by have := hm n; positivity) (by positivity)

theorem initial_value {μ : ℕ → ℝ} {d : ℝ} {f : ℕ → ℂ}
    (hd : 0 < d) (hl : ∀ n, d ≤ μ n) (hf : ExpBound f) :
    Tendsto (fun w : ℂ => w⁻¹ * transform μ w⁻¹ f) (𝓝[≠] 0) (𝓝 (f 0)) := by
  apply ((normalized_initial hd hl hf).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact normalized_eq μ f hw

theorem transform_at_infinity {μ : ℕ → ℝ} {d : ℝ} {f : ℕ → ℂ}
    (hd : 0 < d) (hl : ∀ n, d ≤ μ n) (hf : ExpBound f) :
    Tendsto (fun w : ℂ => transform μ w⁻¹ f) (𝓝[≠] 0) (𝓝 0) := by
  have h := (initial_value hd hl hf).mul (tendsto_id.mono_left nhdsWithin_le_nhds)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hn : w ≠ (0:ℂ) := hw
  dsimp
  field_simp

end
end LaplaceRevisited
