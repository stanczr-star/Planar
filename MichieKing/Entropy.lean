import MichieKing.Coefficients
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Entropy, the factor 8π, and the high-density tail

The Moser–Trudinger and Green estimates enter through a single bound on the
integral of exp(8πv/M). With this hypothesis, all the other inequalities in
the subcritical entropy argument below are proved on a general measure space.
-/
noncomputable section
namespace MichieKing.Entropy
open Real MeasureTheory Set Pressure
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {n v : Ω → ℝ} {M C θ a k : ℝ}

/-- The elementary logarithmic duality inequality, including zero density. -/
theorem young_log {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    s*x ≤ s*log s - s + exp x := by
  rcases hs.eq_or_lt with h|hp
  · subst s; simpa using (exp_pos x).le
  have H := Real.log_le_sub_one_of_pos (div_pos (exp_pos x) hp)
  rw [Real.log_div (exp_pos x).ne' hp.ne', Real.log_exp] at H
  have h := mul_le_mul_of_nonneg_right H hp.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne'] at h
  linarith

/-- Duality with an arbitrary scalar shift. In particular S need not be the
logarithm of a normalizing integral. -/
theorem entropy_dual {q : Ω → ℝ} (hn : ∀ᵐ x ∂μ, 0 ≤ n x)
    (hi : Integrable n μ) (hl : Integrable (fun x => n x * log (n x)) μ)
    (hp : Integrable (fun x => n x * q x) μ)
    (he : Integrable (fun x => exp (q x)) μ) (S : ℝ) :
    (∫ x, n x * q x ∂μ) - S * (∫ x, n x ∂μ) ≤
    (∫ x, n x * log (n x) ∂μ) - (∫ x, n x ∂μ) +
     exp (-S) * ∫ x, exp (q x) ∂μ := by
  have h := integral_mono_ae (hp.sub (hi.const_mul S))
    ((hl.sub hi).add (he.const_mul (exp (-S)))) (by
      filter_upwards [hn] with x hx
      simp only [Pi.sub_apply, Pi.add_apply]
      have h := young_log hx (-S + q x)
      rw [exp_add] at h
      linarith)
  simp only [Pi.sub_apply, Pi.add_apply] at h
  rw [integral_sub hp (hi.const_mul S),
    integral_add (f := fun x => n x * log (n x) - n x) (hl.sub hi) (he.const_mul (exp (-S))),
    integral_sub hl hi, integral_const_mul, integral_const_mul] at h
  exact h

def I (μ : Measure Ω) (n v : Ω → ℝ) := ∫ x, n x * v x ∂μ
def H (μ : Measure Ω) (n : Ω → ℝ) := ∫ x, n x * log (n x) ∂μ

/-- Moser–Trudinger at q=8πv/M with ∫|∇v|²=I. This is the analytic input. -/
def MT (μ : Measure Ω) (n v : Ω → ℝ) (M C : ℝ) : Prop :=
  (∫ x, exp (8*π/M * v x) ∂μ) ≤ exp (C + (4*π/M^2) * I μ n v)

/-- (2.7), including an explicit additive constant. -/
theorem interaction (hM : 0 < M) (hm : ∫ x, n x ∂μ = M)
    (hn : ∀ᵐ x ∂μ, 0 ≤ n x)
    (hi : Integrable n μ) (hl : Integrable (fun x => n x * log (n x)) μ)
    (hp : Integrable (fun x => n x * v x) μ)
    (he : Integrable (fun x => exp (8*π/M * v x)) μ)
    (hmt : MT μ n v M C) :
    I μ n v ≤ M / (4*π) * (H μ n + 1 + (C-1)*M) := by
  let S := C + (4*π/M^2) * I μ n v
  have hbound : exp (-S) * (∫ x, exp (8*π/M * v x) ∂μ) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hmt (exp_pos (-S)).le).trans_eq ?_
    change exp (-S) * exp S = 1
    rw [← exp_add, neg_add_cancel, exp_zero]
  have hprod : Integrable (fun x => n x * (8*π/M * v x)) μ := by
    simpa only [mul_left_comm (n _) (8*π/M)] using hp.const_mul (8*π/M)
  have heq : (∫ x, n x * (8*π/M * v x) ∂μ) = 8*π/M * I μ n v := by
    simp_rw [mul_left_comm (n _) (8*π/M)]
    exact integral_const_mul _ _
  have h := entropy_dual (q := fun x => 8*π/M * v x) hn hi hl hprod he S
  rw [heq, hm] at h
  have hfin : 4*π/M * I μ n v ≤ H μ n + 1 + (C-1)*M := by
    have hid : (4*π/M^2) * I μ n v * M = (4*π/M) * I μ n v := by
      field_simp
    unfold H
    unfold S at h hbound
    rw [add_mul C, hid] at h
    rw [show 8*π/M = 2*(4*π/M) by ring] at h hbound
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div, div_le_iff₀ hM] at hfin
  linarith

def linear (a θ : ℝ) := θ * (log (2 / (a * θ)) - 1)
def energy (a θ : ℝ) (μ : Measure Ω) (n v : Ω → ℝ) :=
  (∫ x, F a θ (n x) ∂μ) - I μ n v / 2

/-- Coercivity for the true kinetic energy F, with no unspecified loss
in the logarithmic coefficient. -/
theorem coercivity (ha : 0 < a) (hθ : 0 < θ) (hM : 0 < M)
    (hm : ∫ x, n x ∂μ = M) (hn : ∀ᵐ x ∂μ, 0 ≤ n x)
    (hi : Integrable n μ) (hl : Integrable (fun x => n x * log (n x)) μ)
    (hp : Integrable (fun x => n x * v x) μ)
    (he : Integrable (fun x => exp (8*π/M * v x)) μ)
    (hF : Integrable (fun x => F a θ (n x)) μ) (hmt : MT μ n v M C) :
    (θ - M/(8*π)) * H μ n + linear a θ*M - M/(8*π)*(1+(C-1)*M)
      ≤ energy a θ μ n v := by
  have h := integral_mono_ae ((hl.const_mul θ).add (hi.const_mul (linear a θ))) hF (by
    filter_upwards [hn] with x hx
    simp only [Pi.add_apply, linear]
    simpa only [mul_assoc] using F_lower ha hθ hx)
  simp only [Pi.add_apply] at h
  rw [integral_add (hl.const_mul θ) (hi.const_mul (linear a θ)),
    integral_const_mul, integral_const_mul, hm] at h
  have hI := interaction hM hm hn hi hl hp he hmt
  have hdiv : M / (4 * π) = 2 * (M / (8 * π)) := by ring
  rw [hdiv] at hI
  unfold energy
  unfold H at *
  linarith

theorem subcritical (M θ : ℝ) : 0 < θ - M / (8*π) ↔ M < 8*π*θ := by
  rw [sub_pos, div_lt_iff₀ (by positivity), mul_comm θ]

theorem pointwise_tail {s : ℝ} (hs : 0 ≤ s) (hk : 1 < k) :
    log k * max (s - k) 0 ≤ s * log s + 1 := by
  rcases le_total s k with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    have hh := young_log hs 0
    rw [exp_zero] at hh
    linarith
  · have hp : 0 < k := by linarith
    rw [max_eq_left (sub_nonneg.mpr h)]
    nlinarith [mul_le_mul_of_nonneg_left (log_le_log hp h) hs,
      mul_nonneg hp.le (log_pos hk).le]

/-- Integrated tail bound leading to (4.2). -/
theorem high_density_tail [IsFiniteMeasure μ] (hk : 1 < k)
    (hn : ∀ᵐ x ∂μ, 0 ≤ n x)
    (hl : Integrable (fun x => n x * log (n x)) μ)
    (hw : Integrable (fun x => max (n x - k) 0) μ) :
    (∫ x, max (n x - k) 0 ∂μ) ≤ (H μ n + μ.real univ) / log k := by
  have h := integral_mono_ae (hw.const_mul (log k)) (hl.add (integrable_const 1)) (by
    filter_upwards [hn] with x hx using pointwise_tail hx hk)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add hl (integrable_const 1), integral_const,
    smul_eq_mul, mul_one] at h
  rw [le_div_iff₀ (log_pos hk), mul_comm]
  exact h

end MichieKing.Entropy
