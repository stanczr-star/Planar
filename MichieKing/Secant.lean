import MichieKing.Uniqueness
import MichieKing.Coefficients
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Quantitative mobility estimate

For the second transport coefficient in Section 6, the actual pressure law gives
θ |m(β)-m(α)|² ≤ (9/4)(β-α)(A(β)-A(α)) globally, including a vacuum endpoint.
The proof uses the monotonicity of a family of affine tests in the mobility
and the primitive of the diffusivity. No derivative at vacuum is required.
-/
noncomputable section

open Set Real MeasureTheory
namespace MichieKing.Secant
open Pressure

variable {a θ x y : ℝ}

/-- The derivative of the pressure slope with respect to the kinetic
parameter is at most 1/2. This bound is attained in the vacuum limit. -/
theorem slopeRate_le_half (hx : 0 < x) : slopeRate x ≤ 1 / 2 := by
  let f (u : ℝ) := exp u ^ 2 - 1 - 2 * u * exp u
  have hd (u : ℝ) : HasDerivAt f (2 * exp u * m0 u) u := by
    have hu := Real.hasDerivAt_exp u
    convert ((hu.pow 2).sub_const 1).sub
      (((hasDerivAt_id' u).const_mul 2).mul hu) using 1
    unfold m0
    ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ))
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).differentiableAt.differentiableWithinAt)
    intro u hu
    rw [interior_Ici] at hu
    rw [(hd u).deriv]
    exact mul_nonneg (by positivity) (m0_pos hu).le
  have h := hm left_mem_Ici hx.le hx.le
  simp only [f, exp_zero] at h
  unfold slopeRate
  rw [div_le_iff₀ (pow_pos (denom_pos hx) 2)]
  linarith

/-- The antiderivative A of D for N = r, with A(0) = 0. -/
def A (a θ x : ℝ) := ∫ u in (0:ℝ)..x, Law.D .slope a θ 0 u

theorem D_continuous (ha : 0 < a) (hθ : 0 < θ) :
    ContinuousOn (Law.D .slope a θ 0) (Ici 0) := by
  have hr := r_continuous ha hθ
  change ContinuousOn (fun s => Law.D .slope a θ 0 s) (Ici 0)
  simpa only [Law.D, Law.N, add_zero] using
    (continuousOn_const (c := θ) |>.mul hr).mul hr

theorem A_continuous (ha : 0 < a) (hθ : 0 < θ) (hx : 0 ≤ x) :
    ContinuousOn (A a θ) (Icc 0 x) := by
  have hi := ((D_continuous ha hθ).mono (show Icc 0 x ⊆ Ici 0 from Icc_subset_Ici_self))
  have hg : IntegrableOn (Law.D .slope a θ 0) (uIcc 0 x) volume := by
    rw [uIcc_of_le hx]
    exact hi.integrableOn_Icc
  have hh := intervalIntegral.continuousOn_primitive_interval hg
  rw [uIcc_of_le hx] at hh
  exact hh

theorem A_deriv (ha : 0 < a) (hθ : 0 < θ) (hx : 0 < x) :
    HasDerivAt (A a θ) (Law.D .slope a θ 0 x) x := by
  have hc := D_continuous ha hθ
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx.le]
    exact hc.mono Icc_subset_Ici_self
  · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
      (hc.mono Ioi_subset_Ici_self) x hx
  · exact hc.continuousAt (Ici_mem_nhds hx)

/-- Formula for the positive-density derivative of s ↦ sr(s). -/
theorem mobility_deriv (ha : 0 < a) (hθ : 0 < θ) (hx : 0 < x) :
    HasDerivAt (Law.mobility .slope a θ 0)
      ((1 + slopeRate (U a (x/θ))) * r a θ x) x := by
  have h := (hasDerivAt_id' x).mul (r_deriv ha hθ hx)
  change HasDerivAt (fun s => Law.mobility .slope a θ 0 s) _ _
  simp only [Law.mobility, Law.N, add_zero]
  convert h using 1
  field_simp

theorem mobility_deriv_sq (ha : 0 < a) (hθ : 0 < θ) (hx : 0 < x) :
    4 * θ * deriv (Law.mobility .slope a θ 0) x ^ 2 ≤ 9 * Law.D .slope a θ 0 x := by
  have hu := U_pos ha (div_pos hx hθ)
  have hlo := slopeRate_pos hu
  have hhi := slopeRate_le_half hu
  have hk : 4 * (1 + slopeRate (U a (x/θ))) ^ 2 ≤ 9 := by
    nlinarith
  rw [(mobility_deriv ha hθ hx).deriv]
  simp only [Law.D, Law.N, add_zero]
  linarith only [mul_le_mul_of_nonneg_right hk
    (show 0 ≤ θ * r a θ x ^ 2 by positivity)]

private def test (a θ z x : ℝ) :=
  9 * A a θ x - 4 * θ * (2 * z * Law.mobility .slope a θ 0 x - z ^ 2 * x)

private theorem test_mono (ha : 0 < a) (hθ : 0 < θ) (hy : 0 ≤ y) (z : ℝ) :
    MonotoneOn (test a θ z) (Icc 0 y) := by
  have hd (u : ℝ) (hu : 0 < u) : HasDerivAt (test a θ z)
      (9 * Law.D .slope a θ 0 u - 4 * θ *
        (2 * z * deriv (Law.mobility .slope a θ 0) u - z ^ 2)) u := by
    have hm := (mobility_deriv ha hθ hu).differentiableAt.hasDerivAt
    have H := ((A_deriv ha hθ hu).const_mul 9).sub
      (((hm.const_mul (2*z)).sub ((hasDerivAt_id' u).const_mul (z^2))).const_mul (4*θ))
    simpa only [mul_one] using H
  have hc : ContinuousOn (test a θ z) (Icc 0 y) := by
    have hr := (r_continuous ha hθ).mono (show Icc 0 y ⊆ Ici 0 from Icc_subset_Ici_self)
    have hA := A_continuous ha hθ hy
    change ContinuousOn (fun s => test a θ z s) (Icc 0 y)
    simp only [test, Law.mobility, Law.N, add_zero]
    fun_prop
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 y) hc
  · intro u hu
    rw [interior_Icc] at hu
    exact (hd u hu.1).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    rw [(hd u hu.1).deriv]
    have hs := mul_nonneg hθ.le (sq_nonneg (deriv (Law.mobility .slope a θ 0) u - z))
    linarith only [hs, mobility_deriv_sq ha hθ hu.1]

private theorem ordered (ha : 0 < a) (hθ : 0 < θ) (hx : 0 ≤ x) (hxy : x < y) :
    4 * θ * (Law.mobility .slope a θ 0 y - Law.mobility .slope a θ 0 x) ^ 2 ≤
      9 * (y - x) * (A a θ y - A a θ x) := by
  let z := (Law.mobility .slope a θ 0 y - Law.mobility .slope a θ 0 x) / (y - x)
  have hd := sub_pos.mpr hxy
  have hy := hx.trans hxy.le
  have hz : z * (y - x) = Law.mobility .slope a θ 0 y - Law.mobility .slope a θ 0 x :=
    div_mul_cancel₀ _ hd.ne'
  have hm := test_mono ha hθ hy z (show x ∈ Icc 0 y from ⟨hx,hxy.le⟩)
    (right_mem_Icc.mpr hy) hxy.le
  unfold test at hm
  have hh : 4 * θ * (2 * z *
      (Law.mobility .slope a θ 0 y - Law.mobility .slope a θ 0 x) - z^2 * (y - x))
      ≤ 9 * (A a θ y - A a θ x) := by linarith only [hm]
  rw [← hz] at hh ⊢
  linarith only [mul_le_mul_of_nonneg_right hh hd.le]

/-- Global secant estimate for the actual Michie–King mobility, including
the case in which one or both densities vanish. -/
theorem mobility_secant (ha : 0 < a) (hθ : 0 < θ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Law.mobility .slope a θ 0 y - Law.mobility .slope a θ 0 x) ^ 2 ≤
      (9 / (4 * θ)) * (y - x) * (A a θ y - A a θ x) := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  rcases lt_trichotomy x y with h|h|h
  · linarith only [ordered ha hθ hx h]
  · subst y; simp
  · linarith only [ordered ha hθ hy h]

/-- Pointwise diffusion pairing in the Neumann inverse test. -/
def pairing (a θ x y : ℝ) : ℝ := (y - x) * (A a θ y - A a θ x)

theorem pairing_nonneg (ha : 0 < a) (hθ : 0 < θ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ pairing a θ x y := by
  have hc : 0 < 9 / (4 * θ) := by positivity
  apply nonneg_of_mul_nonneg_right _ hc
  unfold pairing
  rw [← mul_assoc]
  exact (sq_nonneg _).trans (mobility_secant ha hθ hx hy)

/-- Young's inequality applied directly to the pointwise secant bound. -/
theorem pointwise_absorption (ha : 0 < a) (hθ : 0 < θ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (w : ℝ) :
    2 * ((Law.mobility .slope a θ 0 y - Law.mobility .slope a θ 0 x) * w) ≤
      pairing a θ x y + 9 / (4 * θ) * w^2 := by
  let c : ℝ := 9 / (4 * θ)
  let m := Law.mobility .slope a θ 0 y - Law.mobility .slope a θ 0 x
  have hc : 0 < c := by unfold c; positivity
  have h : m^2 ≤ c * pairing a θ x y := by
    unfold pairing
    rw [← mul_assoc]
    exact mobility_secant ha hθ hx hy
  change 2 * (m * w) ≤ pairing a θ x y + c * w^2
  apply le_of_mul_le_mul_left _ hc
  linarith only [sq_nonneg (m - c * w), h]

/-- Integrated absorption on a general spatial measure. Take w to be the
scalar product of the potential gradient with the gradient of the Neumann
inverse of the density difference. -/
theorem integrated_absorption {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g w : Ω → ℝ} (ha : 0 < a) (hθ : 0 < θ)
    (hf : ∀ᵐ u ∂μ, 0 ≤ f u) (hg : ∀ᵐ u ∂μ, 0 ≤ g u)
    (hi : Integrable (fun u =>
      (Law.mobility .slope a θ 0 (g u) - Law.mobility .slope a θ 0 (f u)) * w u) μ)
    (hd : Integrable (fun u => pairing a θ (f u) (g u)) μ)
    (hw : Integrable (fun u => w u ^ 2) μ) :
    2 * (∫ u, (Law.mobility .slope a θ 0 (g u) - Law.mobility .slope a θ 0 (f u))
      * w u ∂μ) ≤
    (∫ u, pairing a θ (f u) (g u) ∂μ) + 9 / (4 * θ) * ∫ u, w u ^ 2 ∂μ := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hd
    (hw.const_mul (9 / (4*θ)))]
  apply integral_mono_ae (hi.const_mul 2) (hd.add (hw.const_mul _))
  filter_upwards [hf, hg] with u hu hv
  exact pointwise_absorption ha hθ hu hv (w u)

/-- For N = r, the actual space integrals in (6.1), boundedness estimates
for the potential terms and the time energy representation imply a vanishing
inverse energy. The spatial domain is any measure space. -/
theorem inverse_energy_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g w : ℝ → Ω → ℝ} {Y Z : ℝ → ℝ} {C H T : ℝ}
    (ha : 0 < a) (hθ : 0 < θ) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (e : Uniqueness.Energy T Y Z)
    (hdata : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      (∀ᵐ u ∂μ, 0 ≤ f t u) ∧ (∀ᵐ u ∂μ, 0 ≤ g t u) ∧
      Integrable (fun u =>
        (Law.mobility .slope a θ 0 (g t u) - Law.mobility .slope a θ 0 (f t u)) * w t u) μ ∧
      Integrable (fun u => pairing a θ (f t u) (g t u)) μ ∧
      Integrable (fun u => w t u ^ 2) μ ∧
      (∫ u, w t u ^ 2 ∂μ) ≤ C * Y t ∧
      Z t / 2 + (∫ u, pairing a θ (f t u) (g t u) ∂μ) ≤
        (∫ u, (Law.mobility .slope a θ 0 (g t u) - Law.mobility .slope a θ 0 (f t u))
          * w t u ∂μ) + H * Y t) :
    ∀ t ∈ Icc 0 T, Y t = 0 := by
  apply Uniqueness.gronwall_zero (a := fun _ => 9 / (4*θ) * C + 2 * H)
    e intervalIntegrable_const
  · exact Filter.Eventually.of_forall (fun _ => by positivity)
  filter_upwards [hdata] with t ht
  obtain ⟨hf, hg, hi, hd, hw, hwY, hbal⟩ := ht
  have hp : 0 ≤ ∫ u, pairing a θ (f t u) (g t u) ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hf, hg] with u hu hv
    exact pairing_nonneg ha hθ hu hv
  have hb := integrated_absorption ha hθ hf hg hi hd hw
  have hc := mul_le_mul_of_nonneg_left hwY (by positivity : 0 ≤ 9 / (4*θ))
  linarith only [hbal, hp, hb, hc]

end MichieKing.Secant
