import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Entropy tails, absorption, and propagation of the second moment

Section 4 of Stańczy and Bors. All spatial inequalities below are stated
for real-valued integrals. The high-density interpolations and the initial
energy estimate from the variational problem are inputs. The time argument
is given both for pointwise differentiation and for an almost everywhere
differential inequality with the fundamental theorem of calculus for the
weighted quantity supplied explicitly.
-/

noncomputable section
namespace MichieKing.L2Estimate

open MeasureTheory Filter Set

/-- Inequality (4.2), with no division by the density at vacuum. -/
theorem pointwise_tail {s k : ℝ} (hs : 0 ≤ s) (hk : 1 < k) :
    Real.log k * max (s - k) 0 ≤ s * max (Real.log s) 0 := by
  have hk₀ : 0 < k := zero_lt_one.trans hk
  by_cases h : s ≤ k
  · rw [max_eq_right (sub_nonpos.mpr h), mul_zero]
    exact mul_nonneg hs (le_max_right _ _)
  · have hsk := lt_of_not_ge h
    rw [mul_comm]
    exact mul_le_mul (max_le (sub_le_self _ hk₀.le) hs)
      ((Real.log_le_log hk₀ hsk.le).trans (le_max_left _ _)) (Real.log_pos hk).le hs

/-- Entropy controls the L¹ norm of the excess at any cutoff k > 1. -/
theorem entropy_tail {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {n : X → ℝ} {k E : ℝ} (hn : ∀ᵐ x ∂μ, 0 ≤ n x) (hk : 1 < k)
    (hw : Integrable (fun x => max (n x - k) 0) μ)
    (hi : Integrable (fun x => n x * max (Real.log (n x)) 0) μ)
    (he : (∫ x, n x * max (Real.log (n x)) 0 ∂μ) ≤ E) :
    (∫ x, max (n x - k) 0 ∂μ) ≤ E / Real.log k := by
  rw [le_div_iff₀ (Real.log_pos hk), mul_comm, ← integral_const_mul]
  exact (integral_mono_ae (hw.const_mul _) hi (hn.mono fun _ hx =>
    pointwise_tail hx hk)).trans he

/-- A fixed cutoff sufficient to absorb the entropy tail whenever the
high-density diffusivity is at least d and k must be above a given k₀. -/
theorem choose_cutoff {C E d k₀ : ℝ} (hd : 0 < d) :
    ∃ k : ℝ, 1 < k ∧ k₀ ≤ k ∧ 8 * C * E ≤ d * Real.log k := by
  let k := max k₀ (Real.exp (max 1 (8 * C * E / d)))
  have he : Real.exp (max 1 (8 * C * E / d)) ≤ k := le_max_right _ _
  have hx : 0 < max (1 : ℝ) (8 * C * E / d) := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨k, (Real.one_lt_exp_iff.mpr hx).trans_le he, le_max_left _ _, ?_⟩
  have hl := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_exp] at hl
  rw [mul_comm d, ← div_le_iff₀ hd]
  exact (le_max_right _ _).trans hl

/-- Pointwise cubic estimate for the high-density splitting. -/
theorem cubic_split {s k : ℝ} (hk : 0 ≤ k) :
    s ^ 3 ≤ 4 * (max (s - k) 0) ^ 3 + 4 * k ^ 3 := by
  let w := max (s - k) 0
  have hw : 0 ≤ w := le_max_right _ _
  have hsk : s ≤ w + k := by linarith [show s - k ≤ w from le_max_left _ _]
  calc
    _ ≤ (w + k) ^ 3 := (Odd.strictMono_pow (by decide : Odd 3)).monotone hsk
    _ ≤ 4 * w ^ 3 + 4 * k ^ 3 := by
      nlinarith [mul_nonneg (add_nonneg hw hk) (sq_nonneg (w - k))]

/-- Absorption of the cubic term. W is the integral of the excess, Z its
cubic moment, V the domain volume, X the squared gradient norm, N₃ the
cubic moment of n. -/
theorem cubic_absorption {k d C E W X Z M V N₃ : ℝ}
    (hk : 1 < k) (hC : 0 ≤ C) (hX : 0 ≤ X) (hW : 0 ≤ W)
    (hM : W ≤ M) (hsmall : 8 * C * E ≤ d * Real.log k)
    (htail : W ≤ E / Real.log k)
    (hGN : Z ≤ C * W * X + C * W ^ 3)
    (hsplit : N₃ ≤ 4 * Z + 4 * k ^ 3 * V) :
    N₃ ≤ d / 2 * X + (4 * C * M ^ 3 + 4 * k ^ 3 * V) := by
  have ht := (le_div_iff₀ (Real.log_pos hk)).mp htail
  have hcoef : 8 * C * W ≤ d := by
    apply (mul_le_mul_iff_left₀ (Real.log_pos hk)).mp
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 8 * C)).trans hsmall
  have hx := mul_le_mul_of_nonneg_right hcoef hX
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW hM 3) hC
  linarith

/-- The spatial cubic bound used by the propagation estimate, derived from
the entropy bound, the mass and the first planar interpolation estimate. -/
theorem integral_cubic_absorption {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {n : Ω → ℝ} {k d C E X : ℝ}
    (hk : 1 < k) (hC : 0 ≤ C) (hX : 0 ≤ X) (hsmall : 8 * C * E ≤ d * Real.log k)
    (hn : ∀ᵐ x ∂μ, 0 ≤ n x)
    (hn₁ : Integrable n μ) (hn₃ : Integrable (fun x => n x ^ 3) μ)
    (hw₁ : Integrable (fun x => max (n x - k) 0) μ)
    (hw₃ : Integrable (fun x => max (n x - k) 0 ^ 3) μ)
    (hi : Integrable (fun x => n x * max (Real.log (n x)) 0) μ)
    (he : (∫ x, n x * max (Real.log (n x)) 0 ∂μ) ≤ E)
    (hGN : let W := ∫ x, max (n x - k) 0 ∂μ
           (∫ x, max (n x - k) 0 ^ 3 ∂μ) ≤ C * W * X + C * W ^ 3) :
    (∫ x, n x ^ 3 ∂μ) ≤ d / 2 * X +
      (4 * C * (∫ x, n x ∂μ) ^ 3 + 4 * k ^ 3 * μ.real univ) := by
  have hk₀ := zero_le_one.trans hk.le
  have hmass : (∫ x, max (n x - k) 0 ∂μ) ≤ ∫ x, n x ∂μ :=
    integral_mono_ae hw₁ hn₁ (hn.mono fun _ hx => max_le (sub_le_self _ hk₀) hx)
  refine cubic_absorption hk hC hX (integral_nonneg (fun _ => le_max_right _ _))
    hmass hsmall (entropy_tail hn hk hw₁ hi he) hGN ?_
  have hsplit := integral_mono hn₃
    ((hw₃.const_mul (4 : ℝ)).add (integrable_const (4 * k ^ 3)))
    (fun x => cubic_split (s := n x) hk₀)
  simp only [Pi.add_apply] at hsplit
  rw [integral_add (hw₃.const_mul (4 : ℝ)) (integrable_const _),
      integral_const_mul, integral_const, smul_eq_mul] at hsplit
  linarith

/-- The factor multiplying the square u² = τ² ‖v_t‖₂². -/
def factor (A d : ℝ) : ℝ := A ^ 2 + 4 * A ^ 2 / d

/-- Young absorption of the extra term produced by the parabolic potential.
X and Y are squared norms, u = τ ‖v_t‖₂, and N₄ = ‖n‖₄². -/
theorem relaxation_absorption {X Y u N₄ A d : ℝ} (hd : 0 < d)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hu : 0 ≤ u)
    (h4 : N₄ ≤ A * (1 + Real.sqrt X * (1 + Real.sqrt Y))) :
    2 * u * N₄ ≤ d / 2 * X + 1 + factor A d * u ^ 2 * (1 + Y) := by
  have hcross : 2 * u * A * Real.sqrt X * (1 + Real.sqrt Y) ≤
      d / 2 * X + 4 * A ^ 2 / d * u ^ 2 * (1 + Y) := by
    have hu₂ : (1 + Real.sqrt Y) ^ 2 ≤ 2 * (1 + Y) := by
      nlinarith [Real.sq_sqrt hY, sq_nonneg (Real.sqrt Y - 1)]
    have hb := mul_le_mul_of_nonneg_left hu₂ (sq_nonneg (2 * A * u))
    have hc := sq_nonneg (d * Real.sqrt X - 2 * A * u * (1 + Real.sqrt Y))
    have hx := congrArg (fun z : ℝ => d ^ 2 * z) (Real.sq_sqrt hX)
    dsimp at hx
    field_simp
    linarith
  have hlin : 2 * u * A ≤ 1 + A ^ 2 * u ^ 2 * (1 + Y) := by
    nlinarith [sq_nonneg (A * u - 1), mul_nonneg (sq_nonneg (A * u)) hY]
  have hN := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * u)
  unfold factor
  linarith

/-- The damped inequality for 1+Y, with the coefficient of u² explicit. -/
theorem damped_inequality {X Y Y' u N₃ N₄ A B G d : ℝ} (hd : 0 < d)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hu : 0 ≤ u)
    (hstart : Y' / 2 + d * X ≤ N₃ + u * N₄)
    (h3 : N₃ ≤ d / 2 * X + B)
    (h4 : N₄ ≤ A * (1 + Real.sqrt X * (1 + Real.sqrt Y))) (hYX : Y ≤ G + X) :
    Y' + d / 2 * (1 + Y) ≤
      2 * B + 1 + d / 2 * (1 + G) + factor A d * u ^ 2 * (1 + Y) := by
  linarith [relaxation_absorption hd hX hY hu h4, mul_le_mul_of_nonneg_left hYX hd.le]

/-- Z is 1+Y. b is the cumulative coefficient of Z, normalized to vanish
at s. The last term subtracts an explicit upper bound on the forcing. -/
def weighted (s a F : ℝ) (Z b : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (a * (x - s) - b x) * Z x - (F / a) * Real.exp (a * (x - s))

def weightedRate (s a F : ℝ) (Z b : ℝ → ℝ) (x z' b' : ℝ) : ℝ :=
  Real.exp (a * (x - s) - b x) * (z' + (a - b') * Z x) -
    F * Real.exp (a * (x - s))

theorem weighted_deriv {s a F x z' b' : ℝ} {Z b : ℝ → ℝ} (ha : 0 < a)
    (hz : HasDerivAt Z z' x) (hb : HasDerivAt b b' x) :
    HasDerivAt (weighted s a F Z b) (weightedRate s a F Z b x z' b') x := by
  have ht : HasDerivAt (fun y : ℝ => a * (y - s)) a x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).sub_const s).const_mul a
  have h := (((ht.sub hb).exp).mul hz).sub (ht.exp.const_mul (F / a))
  unfold weighted weightedRate
  convert h using 1
  simp only [Pi.sub_apply]
  field_simp
  ring

theorem weighted_nonpos {s a F x z' b' : ℝ} {Z b : ℝ → ℝ} (hF : 0 ≤ F)
    (hb : 0 ≤ b x) (hineq : z' + a * Z x ≤ F + b' * Z x) :
    weightedRate s a F Z b x z' b' ≤ 0 := by
  unfold weightedRate
  apply sub_nonpos.mpr
  calc
    _ ≤ Real.exp (a * (x - s) - b x) * F :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ ≤ Real.exp (a * (x - s)) * F :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (sub_le_self _ hb)) hF
    _ = _ := mul_comm _ _

/-- Recover a comparison with exponential damping at the initial time. -/
theorem weighted_comparison {s t a F : ℝ} {Z b : ℝ → ℝ} (hbs : b s = 0)
    (hw : weighted s a F Z b t ≤ weighted s a F Z b s) :
    Z t ≤ Real.exp (b t) * (Real.exp (-(a * (t - s))) * Z s +
      (1 - Real.exp (-(a * (t - s)))) * (F / a)) := by
  unfold weighted at hw
  rw [hbs, sub_self, mul_zero, sub_zero, Real.exp_zero, one_mul, mul_one] at hw
  rw [Real.exp_sub] at hw
  rw [Real.exp_neg]
  have hpos := Real.exp_pos (a * (t - s))
  have hbpos := Real.exp_pos (b t)
  generalize F / a = c at hw ⊢
  field_simp at hw ⊢
  linarith

/-- Uniform-in-time bound. Only the cumulative perturbation at t is
needed, with no smallness assumption on its upper bound. -/
theorem weighted_bound {s t a F K : ℝ} {Z b : ℝ → ℝ} (hst : s ≤ t)
    (ha : 0 < a) (hz : 0 ≤ Z s) (hbs : b s = 0) (hbt : b t ≤ K)
    (hw : weighted s a F Z b t ≤ weighted s a F Z b s) :
    Z t ≤ Real.exp K * max (Z s) (F / a) := by
  have he : Real.exp (-(a * (t - s))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le (sub_nonneg.mpr hst)))
  have hmax : Real.exp (-(a * (t - s))) * Z s +
      (1 - Real.exp (-(a * (t - s)))) * (F / a) ≤ max (Z s) (F / a) := by
    have hu := mul_le_mul_of_nonneg_left (le_max_left (Z s) (F / a))
      (Real.exp_pos (-(a * (t - s)))).le
    have hv := mul_le_mul_of_nonneg_left (le_max_right (Z s) (F / a)) (sub_nonneg.mpr he)
    linarith
  refine (weighted_comparison hbs hw).trans ?_
  exact (mul_le_mul_of_nonneg_left hmax (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hbt)
      (le_max_of_le_left hz))

/-- The absolutely continuous version. hFTC is the ordinary
fundamental theorem of calculus applied to the weighted scalar function. -/
theorem damped_bound_ae {s t a F K : ℝ} {Z b : ℝ → ℝ} (hst : s ≤ t)
    (ha : 0 < a) (hF : 0 ≤ F) (hz : 0 ≤ Z s) (hbs : b s = 0) (hbt : b t ≤ K)
    (hFTC : weighted s a F Z b t - weighted s a F Z b s =
      ∫ x in Icc s t, deriv (weighted s a F Z b) x)
    (hdiff : ∀ᵐ x ∂volume.restrict (Icc s t), DifferentiableAt ℝ Z x ∧
      DifferentiableAt ℝ b x ∧ 0 ≤ b x ∧ deriv Z x + a * Z x ≤ F + deriv b x * Z x) :
    Z t ≤ Real.exp K * max (Z s) (F / a) := by
  apply weighted_bound hst ha hz hbs hbt
  rw [← sub_nonpos, hFTC]
  apply integral_nonpos_of_ae
  filter_upwards [hdiff] with x hx
  obtain ⟨hZx, hbx, hb, hi⟩ := hx
  change deriv (weighted s a F Z b) x ≤ 0
  rw [(weighted_deriv (s := s) (F := F) ha hZx.hasDerivAt hbx.hasDerivAt).deriv]
  exact weighted_nonpos hF hb hi

/-- The classical version needs no extra FTC input. -/
theorem damped_bound {s t a F K : ℝ} {Z b : ℝ → ℝ} (hst : s ≤ t)
    (ha : 0 < a) (hF : 0 ≤ F) (hz : 0 ≤ Z s) (hbs : b s = 0) (hbt : b t ≤ K)
    (hZ : ContinuousOn Z (Icc s t)) (hb : ContinuousOn b (Icc s t))
    (hdiff : ∀ x ∈ Ioo s t, DifferentiableAt ℝ Z x ∧ DifferentiableAt ℝ b x ∧
      0 ≤ b x ∧ deriv Z x + a * Z x ≤ F + deriv b x * Z x) :
    Z t ≤ Real.exp K * max (Z s) (F / a) := by
  apply weighted_bound hst ha hz hbs hbt
  have hc : ContinuousOn (weighted s a F Z b) (Icc s t) := by
    unfold weighted
    fun_prop
  have hm : AntitoneOn (weighted s a F Z b) (Icc s t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x =>
      weightedRate s a F Z b x (deriv Z x) (deriv b x)) (convex_Icc s t) hc
    · rw [interior_Icc]
      intro x hx
      obtain ⟨hZx, hbx, _⟩ := hdiff x hx
      exact (weighted_deriv ha hZx.hasDerivAt hbx.hasDerivAt).hasDerivWithinAt
    · rw [interior_Icc]
      intro x hx
      obtain ⟨_, _, hbx, hi⟩ := hdiff x hx
      exact weighted_nonpos hF hbx hi
  exact hm (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst

/-- Cumulative coefficient of 1+Y. v records the spatial L² norm of the
potential time derivative, not the potential itself. -/
def cumulative (A d τ s : ℝ) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  factor A d * τ ^ 2 * ∫ x in Icc s t, v x ^ 2

theorem cumulative_nonneg {A d τ s t : ℝ} {v : ℝ → ℝ} (hd : 0 < d) :
    0 ≤ cumulative A d τ s v t := by
  unfold cumulative factor
  exact mul_nonneg (by positivity) (integral_nonneg (fun _ => sq_nonneg _))

/-- The extra relaxation contribution to the integrating factor is at most
of order τ under the parabolic energy dissipation estimate. -/
theorem cumulative_bound {A d τ s t E : ℝ} {v : ℝ → ℝ} (hd : 0 < d) (hτ : 0 ≤ τ)
    (hE : τ * (∫ x in Icc s t, v x ^ 2) ≤ E) :
    cumulative A d τ s v t ≤ τ * (factor A d * E) := by
  have hf : 0 ≤ factor A d := by unfold factor; positivity
  unfold cumulative
  calc
    _ = τ * (factor A d * (τ * (∫ x in Icc s t, v x ^ 2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hf) hτ

/-- Uniform second-moment bound from the energy and spatial estimates on
any finite time interval. Here Y = ‖n‖₂², X = ‖∇(n-k)₊‖₂²,
N₃ = ∫ n³, N₄ = ‖n‖₄², and v = ‖∂ₜv‖₂.
The bound has no dependence on the length of the interval or on τ.
The hypotheses explicitly include the time differentiation and FTC facts
for an absolutely continuous weak trajectory. -/
theorem uniform_second_moment
    {s t τ d A B G E : ℝ} {Y X N₃ N₄ v : ℝ → ℝ}
    (hst : s ≤ t) (hd : 0 < d) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (hB : 0 ≤ B)
    (hG : 0 ≤ G) (hE : 0 ≤ E) (hYs : 0 ≤ Y s)
    (hdiss : τ * (∫ x in Icc s t, v x ^ 2) ≤ E)
    (hFTC : let F := 2 * B + 1 + d / 2 * (1 + G)
            let U := weighted s (d / 2) F (fun x => 1 + Y x) (cumulative A d τ s v)
            U t - U s = ∫ x in Icc s t, deriv U x)
    (hdata : ∀ᵐ x ∂volume.restrict (Icc s t),
      DifferentiableAt ℝ Y x ∧
      HasDerivAt (cumulative A d τ s v) (factor A d * (τ * v x) ^ 2) x ∧
      0 ≤ X x ∧ 0 ≤ Y x ∧ 0 ≤ v x ∧
      deriv Y x / 2 + d * X x ≤ N₃ x + τ * v x * N₄ x ∧
      N₃ x ≤ d / 2 * X x + B ∧
      N₄ x ≤ A * (1 + Real.sqrt (X x) * (1 + Real.sqrt (Y x))) ∧ Y x ≤ G + X x) :
    1 + Y t ≤ Real.exp (factor A d * E) *
      max (1 + Y s) ((2 * B + 1 + d / 2 * (1 + G)) / (d / 2)) := by
  have hf : 0 ≤ factor A d := by unfold factor; positivity
  have hbs : cumulative A d τ s v s = 0 := by simp [cumulative]
  have hbt : cumulative A d τ s v t ≤ factor A d * E :=
    (cumulative_bound hd hτ hdiss).trans
      (mul_le_of_le_one_left (mul_nonneg hf hE) hτ')
  apply damped_bound_ae (Z := fun x => 1 + Y x) hst (by positivity)
    (by positivity) (by change 0 ≤ 1 + Y s; positivity) hbs hbt hFTC
  filter_upwards [hdata] with x hx
  obtain ⟨hy, hb, hX, hY, hv, hstart, h3, h4, hYX⟩ := hx
  have hZ : HasDerivAt (fun z => 1 + Y z) (deriv Y x) x := hy.hasDerivAt.const_add 1
  refine ⟨hZ.differentiableAt, hb.differentiableAt, cumulative_nonneg hd, ?_⟩
  rw [hZ.deriv, hb.deriv]
  exact damped_inequality hd hX hY (mul_nonneg hτ hv) hstart h3 h4 hYX

end MichieKing.L2Estimate
