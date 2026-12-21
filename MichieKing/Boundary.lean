import MichieKing.Secant

/-!
# Renormalized boundary law, Section 5.2

The spatial part of the limiting argument in (5.7) uses the actual
Michie–King coefficients. We prove that the *whole* regularized source is
dominated by the absolute value of the limiting source, even at vacuum.
The two terms have a common nonnegative multiplier bounded by 1/2.
-/
noncomputable section

open Set Real MeasureTheory Filter
open scoped Topology
namespace MichieKing.Boundary
open Pressure

variable {a θ x y δ : ℝ}

private theorem aux_pos (hx : 0 < x) : 0 ≤ exp x * (x - 2) + x + 2 := by
  let f (z : ℝ) := exp z * (z - 2) + z + 2
  have hd (z : ℝ) : HasDerivAt f (exp z * (z - 1) + 1) z := by
    have hz := hasDerivAt_id' z
    convert (((Real.hasDerivAt_exp z).mul (hz.sub_const 2)).add hz).add_const 2 using 1
    ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ))
      (fun z _ => (hd z).continuousAt.continuousWithinAt)
      (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
    intro z hz
    rw [interior_Ici] at hz
    rw [(hd z).deriv]
    have h := slopeRate_pos hz
    unfold slopeRate at h
    rw [lt_div_iff₀ (pow_pos (denom_pos hz) 2), zero_mul] at h
    exact h.le
  have h := hm left_mem_Ici hx.le hx.le
  norm_num [f] at h
  exact h

theorem slopeRate_antitone : AntitoneOn slopeRate (Ioi 0) := by
  have hd (z : ℝ) (hz : 0 < z) :
      HasDerivAt slopeRate
      (-(exp z * (exp z * (z - 2) + z + 2)) / (exp z - 1)^3) z := by
    have he := Real.hasDerivAt_exp z
    have hn := (he.mul ((hasDerivAt_id' z).sub_const 1)).add_const 1
    have hl := denom_pos hz
    convert hn.fun_div ((he.sub_const 1).pow 2) (pow_pos hl 2).ne' using 1
    simp only [Pi.mul_apply, Pi.pow_apply]
    field_simp
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ioi (0:ℝ))
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt)
  intro z hz
  have hz' : 0 < z := interior_subset hz
  rw [(hd z hz').deriv]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg (exp_pos z).le (aux_pos hz')))
    (pow_pos (denom_pos hz') 3).le

theorem slopeRate_continuous (hx : 0 < x) : ContinuousAt slopeRate x := by
  have hd := (pow_pos (denom_pos hx) 2).ne'
  unfold slopeRate
  exact ContinuousAt.div (by fun_prop) (by fun_prop) hd

private theorem monotone_r (ha : 0 < a) (hθ : 0 < θ) : MonotoneOn (r a θ) (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ)) (r_continuous ha hθ)
  · intro z hz
    rw [interior_Ici] at hz
    exact (r_deriv ha hθ hz).differentiableAt.differentiableWithinAt
  intro z hz
  rw [interior_Ici] at hz
  rw [(r_deriv ha hθ hz).deriv]
  exact mul_nonneg (slopeRate_pos (U_pos ha (div_pos hz hθ))).le
    (div_pos (r_pos ha hθ hz) hz).le

/-- Ratio multiplying g in the regularized flux. -/
def ratio (a θ δ s : ℝ) := r a θ s / r a θ (s + δ)

/-- Common weight of the two source terms after factoring out
θ r(s) Q / s − V. -/
def weight (a θ δ s : ℝ) :=
  ratio a θ δ s * (s / (s + δ)) * slopeRate (U a ((s+δ)/θ))

/-- The regularized right-hand side, including scalar factors from the
test function in Q and V. At zero its value is zero by totalized division. -/
def source (a θ δ s Q V : ℝ) :=
  deriv (r a θ) (s+δ) / r a θ (s+δ)^2 *
    (θ * r a θ s ^ 2 * Q - s * r a θ s * V)

theorem ratio_bounds (ha : 0 < a) (hθ : 0 < θ) (hx : 0 ≤ x) (hδ : 0 ≤ δ) :
    0 ≤ ratio a θ δ x ∧ ratio a θ δ x ≤ 1 := by
  have hl := (r_bounds ha hθ hx).1
  have hu := (r_bounds ha hθ (add_nonneg hx hδ)).1
  have h := monotone_r ha hθ hx (add_nonneg hx hδ) (le_add_of_nonneg_right hδ)
  exact ⟨div_nonneg hl hu, div_le_one_of_le₀ h hu⟩

theorem weight_bounds (ha : 0 < a) (hθ : 0 < θ) (hx : 0 ≤ x) (hδ : 0 ≤ δ) :
    0 ≤ weight a θ δ x ∧ weight a θ δ x ≤ weight a θ 0 x ∧
      weight a θ 0 x ≤ 1/2 := by
  rcases hx.eq_or_lt with h|h
  · subst x; norm_num [weight]
  have hr := r_pos ha hθ h
  have ht := add_pos_of_pos_of_nonneg h hδ
  have hz := U_pos ha (div_pos h hθ)
  have hz' := U_pos ha (div_pos ht hθ)
  have hu : U a (x/θ) ≤ U a ((x+δ)/θ) := by
    apply ((density_strict ha).le_iff_le hz.le hz'.le).mp
    rw [density_U ha (div_pos h hθ).le, density_U ha (div_pos ht hθ).le]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hδ) hθ.le
  have hs := slopeRate_antitone hz hz' hu
  have hh : weight a θ 0 x = slopeRate (U a (x/θ)) := by
    simp [weight, ratio, h.ne', hr.ne']
  rw [hh]
  obtain ⟨hl,hh'⟩ := ratio_bounds ha hθ h.le hδ
  have hp := slopeRate_pos hz'
  unfold weight
  refine ⟨mul_nonneg (mul_nonneg hl (div_pos h ht).le) hp.le, ?_, Secant.slopeRate_le_half hz⟩
  apply le_trans _ hs
  apply mul_le_of_le_one_left hp.le
  exact mul_le_one₀ hh' (div_pos h ht).le
    (div_le_one_of_le₀ (le_add_of_nonneg_right hδ) ht.le)

theorem source_factor (ha : 0 < a) (hθ : 0 < θ) (hx : 0 ≤ x) (hδ : 0 ≤ δ)
    (Q V : ℝ) :
    source a θ δ x Q V = weight a θ δ x * (θ * r a θ x / x * Q - V) := by
  rcases hx.eq_or_lt with h|h
  · subst x; simp [source, weight, r_vacuum ha]
  have ht := add_pos_of_pos_of_nonneg h hδ
  have hr := r_pos ha hθ ht
  unfold source weight ratio
  rw [(r_deriv ha hθ ht).deriv]
  field_simp

theorem source_abs_le (ha : 0 < a) (hθ : 0 < θ) (hx : 0 ≤ x) (hδ : 0 ≤ δ)
    (Q V : ℝ) :
    |source a θ δ x Q V| ≤ |source a θ 0 x Q V| := by
  obtain ⟨h0,h1,_⟩ := weight_bounds ha hθ hx hδ
  rw [source_factor ha hθ hx hδ, source_factor ha hθ hx le_rfl, abs_mul, abs_mul,
    abs_of_nonneg h0, abs_of_nonneg (h0.trans h1)]
  exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

/-- The source B from the renormalized equation, with its prescribed
vacuum value and test factors absorbed into Q and V. -/
def B (a θ s Q V : ℝ) :=
  if s = 0 then 0 else
    θ * deriv (r a θ) s * Q - s * deriv (r a θ) s / r a θ s * V

theorem source_zero (ha : 0 < a) (hθ : 0 < θ) (hx : 0 ≤ x) (Q V : ℝ) :
    source a θ 0 x Q V = B a θ x Q V := by
  rcases hx.eq_or_lt with h|h
  · subst x; simp [source, B, r_vacuum ha]
  have hr := r_pos ha hθ h
  simp only [source, B, if_neg h.ne', add_zero]
  field_simp

theorem B_bound (ha : 0 < a) (hθ : 0 < θ) (hx : 0 ≤ x) (Q V : ℝ) :
    |B a θ x Q V| ≤ |θ * deriv (r a θ) x * Q| + 1/2 * |V| := by
  rcases hx.eq_or_lt with h|h
  · subst x; simp only [B, if_true, abs_zero]; positivity
  have hr := r_pos ha hθ h
  have hu := U_pos ha (div_pos h hθ)
  have he : x * deriv (r a θ) x / r a θ x = slopeRate (U a (x/θ)) := by
    rw [(r_deriv ha hθ h).deriv]
    field_simp
  rw [B, if_neg h.ne', he]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_nonneg (slopeRate_pos hu).le]
  exact mul_le_mul_of_nonneg_right (Secant.slopeRate_le_half hu) (abs_nonneg _)

private theorem ratio_continuous (ha : 0 < a) (hθ : 0 < θ) (hx : 0 < x) :
    ContinuousAt (fun d => ratio a θ d x) 0 := by
  have hc : ContinuousAt (r a θ) (x + 0) := by
    rw [add_zero]
    exact (r_deriv ha hθ hx).continuousAt
  have hn : r a θ (x + 0) ≠ 0 := by simpa using (r_pos ha hθ hx).ne'
  exact continuousAt_const.div (hc.comp (continuousAt_const.add continuousAt_id)) hn

theorem source_tendsto (ha : 0 < a) (hθ : 0 < θ) (hx : 0 ≤ x) (Q V : ℝ) :
    Tendsto (fun d => source a θ d x Q V) (𝓝[>] 0) (𝓝 (B a θ x Q V)) := by
  rcases hx.eq_or_lt with h|h
  · subst x; simp [source, B, r_vacuum ha]
  have hθx : 0 < (x + 0) / θ := by positivity
  have hU := (U_deriv ha hθx).continuousAt
  have hc : ContinuousAt (fun d : ℝ => slopeRate (U a ((x+d)/θ))) 0 :=
    (slopeRate_continuous (U_pos ha hθx)).comp (f := fun d : ℝ => U a ((x+d)/θ))
      (hU.comp (f := fun d : ℝ => (x+d)/θ)
        ((continuousAt_const.add continuousAt_id).div_const θ))
  have hw : ContinuousAt (fun d => weight a θ d x) 0 :=
    ((ratio_continuous ha hθ h).mul
      (continuousAt_const.div (continuousAt_const.add continuousAt_id)
        (by simpa using h.ne'))).mul hc
  rw [← source_zero ha hθ h.le, source_factor ha hθ h.le le_rfl]
  apply ((hw.tendsto.mono_left nhdsWithin_le_nhds).mul_const
    (θ * r a θ x / x * Q - V)).congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact (source_factor ha hθ h.le (le_of_lt hd) Q V).symm

theorem flux_tendsto (ha : 0 < a) (hθ : 0 < θ) (hx : 0 ≤ x)
    {w : ℝ} (hw : x = 0 → w = 0) :
    Tendsto (fun d => ratio a θ d x * w) (𝓝[>] 0) (𝓝 w) := by
  rcases hx.eq_or_lt with h|h
  · rw [hw h.symm]; simp
  have hh : ratio a θ 0 x = 1 := by simp [ratio, (r_pos ha hθ h).ne']
  have ht := (ratio_continuous ha hθ h).tendsto.mul_const w
  rw [hh, one_mul] at ht
  exact ht.mono_left nhdsWithin_le_nhds

/-- Passage to (5.7) for a fixed test function on an arbitrary measured
space–time set. Q and V contain the test function times the gradient
square and the mixed gradient product respectively. The scalar w is the
flux paired with the test gradient. L represents the sum of the time and
initial terms. The hypotheses keep the testing step, the weighted gradient
estimate, and convergence of the time terms explicit. -/
theorem tested_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n Q V w : Ω → ℝ} {L : ℝ → ℝ} {L₀ : ℝ}
    (ha : 0 < a) (hθ : 0 < θ)
    (hn : ∀ᵐ u ∂μ, 0 ≤ n u) (hv : ∀ᵐ u ∂μ, n u = 0 → w u = 0)
    (hQ : Integrable (fun u => θ * deriv (r a θ) (n u) * Q u) μ)
    (hV : Integrable V μ) (hw : Integrable w μ)
    (hm : ∀ d : ℝ, 0 < d → AEStronglyMeasurable
      (fun u => source a θ d (n u) (Q u) (V u)) μ)
    (hf : ∀ d : ℝ, 0 < d → AEStronglyMeasurable
      (fun u => ratio a θ d (n u) * w u) μ)
    (hL : Tendsto L (𝓝[>] 0) (𝓝 L₀))
    (htest : ∀ d : ℝ, 0 < d →
      L d + (∫ u, ratio a θ d (n u) * w u ∂μ) =
        ∫ u, source a θ d (n u) (Q u) (V u) ∂μ) :
    L₀ + (∫ u, w u ∂μ) = ∫ u, B a θ (n u) (Q u) (V u) ∂μ := by
  have hflux : Tendsto (fun d => ∫ u, ratio a θ d (n u) * w u ∂μ)
      (𝓝[>] 0) (𝓝 (∫ u, w u ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => |w u|)
      (eventually_mem_nhdsWithin.mono hf) ?_ hw.abs ?_
    · filter_upwards [self_mem_nhdsWithin] with d hd
      filter_upwards [hn] with u hu
      obtain ⟨hl,hh⟩ := ratio_bounds ha hθ hu (le_of_lt hd)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hl]
      exact mul_le_of_le_one_left (abs_nonneg _) hh
    · filter_upwards [hn, hv] with u hu hvu
      exact flux_tendsto ha hθ hu hvu
  have hsource : Tendsto (fun d => ∫ u, source a θ d (n u) (Q u) (V u) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ u, B a θ (n u) (Q u) (V u) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u => |θ * deriv (r a θ) (n u) * Q u| + 1/2 * |V u|)
      (eventually_mem_nhdsWithin.mono hm) ?_ (hQ.abs.add (hV.abs.const_mul _)) ?_
    · filter_upwards [self_mem_nhdsWithin] with d hd
      filter_upwards [hn] with u hu
      rw [Real.norm_eq_abs]
      refine (source_abs_le ha hθ hu (le_of_lt hd) (Q u) (V u)).trans ?_
      rw [source_zero ha hθ hu]
      exact B_bound ha hθ hu _ _
    · filter_upwards [hn] with u hu
      exact source_tendsto ha hθ hu _ _
  apply tendsto_nhds_unique _ hsource
  exact (hL.add hflux).congr' (eventually_mem_nhdsWithin.mono htest)

/-- Integrability of the limiting source, obtained from the weighted
gradient bound and ordinary integrability of the mixed product. -/
theorem B_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n Q V : Ω → ℝ} (ha : 0 < a) (hθ : 0 < θ)
    (hn : ∀ᵐ u ∂μ, 0 ≤ n u)
    (hQ : Integrable (fun u => θ * deriv (r a θ) (n u) * Q u) μ)
    (hV : Integrable V μ)
    (hm : ∀ d : ℝ, 0 < d → AEStronglyMeasurable
      (fun u => source a θ d (n u) (Q u) (V u)) μ) :
    Integrable (fun u => B a θ (n u) (Q u) (V u)) μ := by
  apply (hQ.abs.add (hV.abs.const_mul (1/2:ℝ))).mono'
  · apply aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0:ℝ))
      (f := fun d u => if 0 < d then source a θ d (n u) (Q u) (V u) else 0)
    · intro d
      by_cases h : 0 < d
      · simpa only [if_pos h] using hm d h
      · simp only [if_neg h]; exact aestronglyMeasurable_const
    · filter_upwards [hn] with u hu
      apply (source_tendsto ha hθ hu (Q u) (V u)).congr'
      filter_upwards [self_mem_nhdsWithin] with d hd
      exact (if_pos (show 0 < d from hd)).symm
  · filter_upwards [hn] with u hu
    rw [Real.norm_eq_abs]
    exact B_bound ha hθ hu _ _

end MichieKing.Boundary
