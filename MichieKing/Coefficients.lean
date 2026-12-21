import MichieKing.Pressure
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The two transport laws and estimates at vacuum

This file uses the explicit inverse of the kinetic moment from Pressure.lean.
No comparison hypothesis on the equation of state is needed. All bounds below
hold up to zero unless strict positivity is stated.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace MichieKing
open Pressure

inductive Law where
  | unit
  | slope
  deriving DecidableEq

namespace Law

/-- Composition with r gives the coefficient N in the paper. -/
def N : Law → ℝ → ℝ
  | .unit, _ => 1
  | .slope, x => x

def D (L : Law) (a θ ε s : ℝ) : ℝ :=
  θ * (r a θ s + ε) * L.N (r a θ s + ε)

def mobility (L : Law) (a θ ε s : ℝ) : ℝ :=
  s * L.N (r a θ s + ε)

theorem N_pos (L : Law) {x : ℝ} (hx : 0 < x) : 0 < L.N x := by
  cases L <;> simp [N, hx]

end Law

variable {a θ s t K ε : ℝ}

@[simp] theorem r_vacuum (ha : 0 < a) (θ : ℝ) : r a θ 0 = 0 := by
  simp [r, Pressure.slope, U_zero ha]

theorem r_bounds (ha : 0 < a) (hθ : 0 < θ) (hs : 0 ≤ s) :
    0 ≤ r a θ s ∧ r a θ s ≤ 1 := by
  rcases hs.eq_or_lt with h|h
  · subst s; simp [r_vacuum ha]
  · have H := slope_bounds ha (div_pos h hθ)
    exact ⟨H.1.le, H.2.le⟩

theorem r_pos (ha : 0 < a) (hθ : 0 < θ) (hs : 0 < s) : 0 < r a θ s :=
  (slope_bounds ha (div_pos hs hθ)).1

/-- Quantitative lower estimate for both (2.3) and (5.1).
It follows from (eᵘ − 1)² ≤ 2m₀² + 4m₀. -/
theorem r_lower (ha : 0 < a) (hθ : 0 < θ) (hs : 0 ≤ s) :
    s ≤ (2*s + 2*a*θ) * r a θ s ^ 2 := by
  rcases hs.eq_or_lt with e|hp
  · subst s; simp [r_vacuum ha]
  let u := U a (s / θ)
  have hu : 0 < u := U_pos ha (div_pos hp hθ)
  have hm := m0_pos hu
  have he := density_U ha (div_pos hp hθ).le
  have eq : s = a * θ / 2 * m0 u := by
    unfold density at he
    rw [eq_div_iff hθ.ne'] at he
    dsimp [u]
    linarith
  have hb : (exp u - 1)^2 ≤ (2*m0 u + 4) * m0 u := by
    have H := m1_nonneg hu.le
    unfold m1 at H
    rw [show exp u - 1 = m0 u + u by unfold m0; ring]
    nlinarith [sq_nonneg (m0 u - u)]
  change s ≤ _ * (m0 u / (exp u - 1))^2
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos (denom_pos hu) 2)]
  calc
    _ ≤ s * ((2*m0 u + 4) * m0 u) := mul_le_mul_of_nonneg_left hb hs
    _ = _ := by rw [eq]; ring

/-- The matching upper estimate uses 1 − u ≤ exp(−u). -/
theorem r_upper (ha : 0 < a) (hθ : 0 < θ) (hs : 0 ≤ s) :
    r a θ s ^ 2 ≤ 2*s/(a*θ) := by
  rcases hs.eq_or_lt with e|hp
  · subst s; simp [r_vacuum ha]
  let u := U a (s / θ)
  have hu : 0 < u := U_pos ha (div_pos hp hθ)
  have he := density_U ha (div_pos hp hθ).le
  have eq : 2*s/(a*θ) = m0 u := by
    unfold density at he
    rw [eq_div_iff hθ.ne'] at he
    rw [div_eq_iff (by positivity : a*θ ≠ 0)]
    dsimp [u]
    linarith
  have hb : m0 u ≤ (exp u - 1)^2 := by
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-u)) (exp_pos u).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hh
    unfold m0
    nlinarith [mul_nonneg (denom_pos hu).le (m0_pos hu).le,
      show 0 ≤ (exp u - 1) * (exp u - 1 - u) from
        mul_nonneg (denom_pos hu).le (m0_pos hu).le]
  change (m0 u / (exp u - 1))^2 ≤ _
  rw [eq, div_pow, div_le_iff₀ (pow_pos (denom_pos hu) 2), sq (m0 u)]
  exact mul_le_mul_of_nonneg_left hb (m0_pos hu).le

/-- The coefficient of the regularization has exactly the curvature used
in the free energy, whichever law is chosen. -/
theorem first_ratio (L : Law) (ha : 0 < a) (hθ : 0 < θ)
    (hε : 0 ≤ ε) (hs : 0 < s) :
    L.D a θ ε s / L.mobility a θ ε s = θ * r a θ s / s + θ*ε/s := by
  have hn := L.N_pos (add_pos_of_pos_of_nonneg (r_pos ha hθ hs) hε)
  unfold Law.D Law.mobility
  field_simp

/-- Uniform strict ellipticity when ε is positive. -/
theorem ellipticity (L : Law) (ha : 0 < a) (hθ : 0 < θ)
    (hε : 0 ≤ ε) (he : ε ≤ 1) (hs : 0 ≤ s) :
    θ * ε^2 ≤ L.D a θ ε s := by
  have hr := (r_bounds ha hθ hs).1
  have hn : ε ≤ L.N (r a θ s + ε) := by
    cases L <;> simp [Law.N, he, hr]
  rw [sq, ← mul_assoc]
  unfold Law.D
  have h : ε ≤ r a θ s + ε := le_add_of_nonneg_left hr
  gcongr

/-- Lower bound Dε ≥ θr² and the second entropy bound s/Dε ≤ C on [0,K]. -/
theorem diff_lower (L : Law) (ha : 0 < a) (hθ : 0 < θ)
    (hε : 0 ≤ ε) (hs : 0 ≤ s) :
    θ * r a θ s ^ 2 ≤ L.D a θ ε s := by
  obtain ⟨hr, hu⟩ := r_bounds ha hθ hs
  have hn : r a θ s ≤ L.N (r a θ s + ε) := by
    cases L <;> simp [Law.N, hu, hε]
  rw [sq, ← mul_assoc]
  unfold Law.D
  have h : r a θ s ≤ r a θ s + ε := le_add_of_nonneg_right hε
  gcongr

def bound (a θ K : ℝ) := 2*K + 2*a*θ

theorem bounded_slope (ha : 0 < a) (hθ : 0 < θ) (hs : 0 ≤ s) (hk : s ≤ K) :
    s ≤ bound a θ K * r a θ s ^ 2 := by
  refine (r_lower ha hθ hs).trans ?_
  unfold bound
  gcongr

theorem second_entropy_curvature (L : Law) (ha : 0 < a) (hθ : 0 < θ)
    (hε : 0 ≤ ε) (hs : 0 < s) (hk : s ≤ K) :
    1 / L.D a θ ε s ≤ bound a θ K / (θ*s) := by
  have hb : 0 < bound a θ K := by
    have hK := hs.trans_le hk
    unfold bound; positivity
  have hr := r_pos ha hθ hs
  have hd := diff_lower L ha hθ hε hs.le
  have hp := lt_of_lt_of_le (by positivity : 0 < θ * r a θ s ^ 2) hd
  rw [div_le_div_iff₀ hp (mul_pos hθ hs)]
  nlinarith only [mul_le_mul_of_nonneg_left (bounded_slope ha hθ hs.le hk) hθ.le,
    mul_le_mul_of_nonneg_left hd hb.le]

/-- At zero we use Lean's totalized division. It gives the continuous value 0. -/
def ratio (a θ ε s : ℝ) := s / (θ * (r a θ s + ε))

theorem second_ratio (L : Law) (ha : 0 < a) (hθ : 0 < θ)
    (hε : 0 ≤ ε) (hs : 0 ≤ s) :
    L.mobility a θ ε s / L.D a θ ε s = ratio a θ ε s := by
  rcases hs.eq_or_lt with e|hp
  · subst s; simp [Law.mobility, ratio]
  have hn := L.N_pos (add_pos_of_pos_of_nonneg (r_pos ha hθ hp) hε)
  unfold Law.D Law.mobility ratio
  rw [mul_div_mul_right _ _ hn.ne']

theorem ratio_uniform_error (ha : 0 < a) (hθ : 0 < θ)
    (hε : 0 ≤ ε) (hs : 0 ≤ s) (hk : s ≤ K) :
    |ratio a θ ε s - ratio a θ 0 s| ≤ (bound a θ K / θ) * ε := by
  have hb : 0 < bound a θ K := by
    have hK := hs.trans hk
    unfold bound; positivity
  rcases hs.eq_or_lt with e|hp
  · subst s; simp only [ratio, zero_div, sub_self, abs_zero]; positivity
  have hr := r_pos ha hθ hp
  have he : 0 < r a θ s + ε := by positivity
  have eq : ratio a θ 0 s - ratio a θ ε s = s * ε / (θ * r a θ s * (r a θ s + ε)) := by
    simp only [ratio, add_zero]
    field_simp
    ring
  rw [abs_sub_comm, eq, abs_of_nonneg (by positivity)]
  have hs' : s ≤ bound a θ K * (r a θ s * (r a θ s + ε)) := by
    refine (bounded_slope ha hθ hs hk).trans (mul_le_mul_of_nonneg_left ?_ hb.le)
    rw [sq]; gcongr; exact le_add_of_nonneg_right hε
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ bound a θ K * (r a θ s * (r a θ s + ε)) * ε := mul_le_mul_of_nonneg_right hs' hε
    _ = _ := by field_simp

theorem r_continuous (ha : 0 < a) (hθ : 0 < θ) :
    ContinuousOn (r a θ) (Ici 0) := by
  intro x hx
  rcases (show 0 ≤ x from hx).eq_or_lt with he|hp
  · subst x
    rw [ContinuousWithinAt, r_vacuum ha]
    have hu : Tendsto (fun s : ℝ => √(2*s/(a*θ))) (𝓝[≥] 0) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ => √(2*s/(a*θ))) := by fun_prop
      simpa using (hc.continuousWithinAt (x := 0) (s := Ici 0)).tendsto
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · filter_upwards [self_mem_nhdsWithin] with s hs using (r_bounds ha hθ hs).1
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Real.le_sqrt_of_sq_le (r_upper ha hθ hs)
  · exact (r_deriv ha hθ hp).continuousAt.continuousWithinAt

end MichieKing
