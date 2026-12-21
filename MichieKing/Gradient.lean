import MichieKing.SecondEntropy
import MichieKing.WeakLimit

/-!
# Strong convergence of the unweighted density gradients

Both endpoints are spatial L² functions. The gradients and drift live in
the space-time L² space, possibly over a different measure. The entropy
identity (5.3) at ε>0 and at ε=0, and the compactness inputs, are required.
No strong convergence of the cross term or of density gradients is assumed.
-/
noncomputable section
namespace MichieKing.Gradient
open MeasureTheory Set Real Filter Pressure WeakLimit
open scoped Topology

variable {a θ ε s K : ℝ} {e y : ℕ → ℝ}

/-- The quotient m/D decays at least as fast as √s at vacuum, uniformly in ε. -/
theorem ratio_sqrt (ha : 0 < a) (hθ : 0 < θ) (he : 0 ≤ ε) (hs : s ∈ Icc 0 K) :
    0 ≤ ratio a θ ε s ∧ ratio a θ ε s ≤ √(s * bound a θ K) / θ := by
  obtain ⟨hl,hu⟩ := hs
  have hr := (r_bounds ha hθ hl).1
  constructor
  · exact div_nonneg hl (mul_nonneg hθ.le (add_nonneg hr he))
  rcases hl.eq_or_lt with h|hp
  · subst s; simp [ratio]
  have hrp := r_pos ha hθ hp
  have hK := hp.trans_le hu
  have hb : 0 < bound a θ K := by unfold bound; positivity
  rw [ratio, mul_comm θ, ← div_div]
  apply div_le_div_of_nonneg_right _ hθ.le
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, div_le_iff₀ (by positivity)]
  have hb' : s ≤ bound a θ K * (r a θ s + ε)^2 := by
    refine (bounded_slope ha hθ hl hu).trans ?_
    gcongr; exact le_add_of_nonneg_right he
  rw [sq s, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb' hl

theorem ratio_seq (ha : 0 < a) (hθ : 0 < θ) (he : ∀ j, 0 ≤ e j)
    (he0 : Tendsto e atTop (𝓝 0)) (hy : ∀ j, y j ∈ Icc 0 K) (hs : s ∈ Icc 0 K)
    (hy0 : Tendsto y atTop (𝓝 s)) :
    Tendsto (fun j => ratio a θ (e j) (y j)) atTop (𝓝 (ratio a θ 0 s)) := by
  rcases hs.1.eq_or_lt with h|hp
  · subst s
    have hu := ((hy0.mul_const (bound a θ K)).sqrt).div_const θ
    simp only [zero_mul, Real.sqrt_zero, zero_div] at hu
    rw [show ratio a θ 0 0 = 0 by simp [ratio]]
    exact squeeze_zero (fun j => (ratio_sqrt ha hθ (he j) (hy j)).1)
      (fun j => (ratio_sqrt ha hθ (he j) (hy j)).2) hu
  have ht := (r_deriv ha hθ hp).continuousAt.tendsto.comp hy0
  have hr := r_pos ha hθ hp
  exact hy0.div ((ht.add he0).const_mul θ) (by positivity)

section Fields
variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def driftCoeff (ha : 0 < a) (hθ : 0 < θ) (he : 0 ≤ ε)
    {n : Lp ℝ 2 μ} (hn : ∀ᵐ x ∂μ, n x ∈ Icc 0 K) :
    Coeff μ (√(K * bound a θ K) / θ) where
  val x := ratio a θ ε (n x)
  meas := by
    have h := ((measurable_slope ha hθ hn).add_const ε).const_mul θ
    exact ((Lp.aestronglyMeasurable n).aemeasurable.div h.aemeasurable).aestronglyMeasurable
  bound := by
    filter_upwards [hn] with x hx
    obtain ⟨hl,hu⟩ := ratio_sqrt ha hθ he hx
    rw [Real.norm_eq_abs, abs_of_nonneg hl]
    refine hu.trans ?_
    have hK := hx.1.trans hx.2
    have hb : 0 ≤ bound a θ K := by unfold bound; positivity
    gcongr; exact hx.2

theorem drift_strong (ha : 0 < a) (hθ : 0 < θ)
    (he : ∀ j, 0 ≤ e j) (he0 : Tendsto e atTop (𝓝 0))
    {n : ℕ → Lp ℝ 2 μ} {n₀ : Lp ℝ 2 μ}
    (hn : ∀ j, ∀ᵐ x ∂μ, n j x ∈ Icc 0 K)
    (hn₀ : ∀ᵐ x ∂μ, n₀ x ∈ Icc 0 K)
    (hc : ∀ᵐ x ∂μ, Tendsto (fun j => n j x) atTop (𝓝 (n₀ x)))
    {gv : ℕ → Lp E 2 μ} {gv₀ : Lp E 2 μ} (hv : Tendsto gv atTop (𝓝 gv₀)) :
    Tendsto (fun j => (driftCoeff ha hθ (he j) (hn j)).act (gv j))
      atTop (𝓝 ((driftCoeff ha hθ (le_refl 0) hn₀).act gv₀)) := by
  refine Coeff.act_strong ?_ hv
  filter_upwards [ae_all_iff.mpr hn, hn₀, hc] with x hx hx₀ hxc
  exact ratio_seq ha hθ he he0 hx hx₀ hxc

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]

/-- Equation (5.3) at the two endpoint traces. -/
def Identity (L : Law) (ha : 0 < a) (hθ : 0 < θ) (he : 0 ≤ ε)
    {n : Lp ℝ 2 μ} (hn : ∀ᵐ x ∂μ, n x ∈ Icc 0 K)
    (u w : Lp ℝ 2 ν) (gn gv : Lp E 2 μ) : Prop :=
  (∫ x, Second.entropy L a θ K ε (w x) ∂ν) + ‖gn‖ ^ 2 =
  (∫ x, Second.entropy L a θ K ε (u x) ∂ν) +
    inner ℝ gn ((driftCoeff ha hθ he hn).act gv)

/-- The last step of Theorem 3 for both physical transport laws. -/
theorem strong_gradient (L : Law) (ha : 0 < a) (hθ : 0 < θ) (hK : 1 ≤ K)
    (he : ∀ j, e j ∈ Icc (0 : ℝ) 1) (he0 : Tendsto e atTop (𝓝 0))
    {n : ℕ → Lp ℝ 2 μ} {n₀ : Lp ℝ 2 μ}
    (hn : ∀ j, ∀ᵐ x ∂μ, n j x ∈ Icc 0 K)
    (hn₀ : ∀ᵐ x ∂μ, n₀ x ∈ Icc 0 K)
    (hc : ∀ᵐ x ∂μ, Tendsto (fun j => n j x) atTop (𝓝 (n₀ x)))
    {u w : ℕ → Lp ℝ 2 ν} {u₀ w₀ : Lp ℝ 2 ν}
    (hu : ∀ j, ∀ᵐ x ∂ν, u j x ∈ Icc 0 K) (hw : ∀ j, ∀ᵐ x ∂ν, w j x ∈ Icc 0 K)
    (hu₀ : ∀ᵐ x ∂ν, u₀ x ∈ Icc 0 K) (hw₀ : ∀ᵐ x ∂ν, w₀ x ∈ Icc 0 K)
    (htu : Tendsto u atTop (𝓝 u₀)) (htw : Tendsto w atTop (𝓝 w₀))
    {gn gv : ℕ → Lp E 2 μ} {gn₀ gv₀ : Lp E 2 μ} {B : ℝ}
    (hv : Tendsto gv atTop (𝓝 gv₀)) (hgn : Strong.WeakTo gn gn₀)
    (hB : ∀ j, ‖gn j‖ ≤ B)
    (hap : ∀ j, Identity L ha hθ (he j).1 (hn j) (u j) (w j) (gn j) (gv j))
    (hlim : Identity L ha hθ le_rfl hn₀ u₀ w₀ gn₀ gv₀) :
    Tendsto gn atTop (𝓝 gn₀) :=
  Strong.gradient_strong hgn hB
    (drift_strong ha hθ (fun j => (he j).1) he0 hn hn₀ hc hv)
    (Second.endpoint L ha hθ hK he he0 hu₀ hu htu)
    (Second.endpoint L ha hθ hK he he0 hw₀ hw htw)
    hap hlim

end Fields
end MichieKing.Gradient
