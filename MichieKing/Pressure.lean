import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Planar Michie–King pressure

Section 2.1 of Stańczy and Bors. All functions use the actual real exponential.
The thermodynamic parameter is recovered by the intermediate value theorem on
the nonnegative half-line. Functions outside the physical range are auxiliary.
-/

noncomputable section

open Set Filter Real
open scoped Topology

namespace MichieKing.Pressure

def m0 (u : ℝ) : ℝ := exp u - 1 - u
def m1 (u : ℝ) : ℝ := m0 u - u ^ 2 / 2

/-- The order-zero kinetic moment. -/
theorem integral_m0 (u : ℝ) : (∫ y in (0 : ℝ)..u, (exp (u - y) - 1)) = m0 u := by
  let G (y : ℝ) := -exp (u - y) - y
  have hd (y : ℝ) : HasDerivAt G (exp (u - y) - 1) y := by
    have hx := (hasDerivAt_id' y).const_sub u
    convert hx.exp.neg.sub (hasDerivAt_id' y) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [G, m0]
  ring

/-- The order-one kinetic moment. -/
theorem integral_m1 (u : ℝ) :
    (∫ y in (0 : ℝ)..u, (exp (u - y) - 1) * y) = m1 u := by
  let G (y : ℝ) := -exp (u - y) * (y + 1) - y ^ 2 / 2
  have hd (y : ℝ) : HasDerivAt G ((exp (u - y) - 1) * y) y := by
    have hi := hasDerivAt_id' y
    have hx := (hi.const_sub u).exp.neg
    convert (hx.mul (hi.add_const 1)).sub ((hi.pow 2).div_const 2) using 1
    simp only [Pi.neg_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [G, m1, m0]
  ring

@[simp] theorem m0_zero : m0 0 = 0 := by simp [m0]
@[simp] theorem m1_zero : m1 0 = 0 := by simp [m1]

theorem m0_pos {u : ℝ} (hu : 0 < u) : 0 < m0 u := by
  unfold m0
  linarith [Real.add_one_lt_exp hu.ne']

theorem m0_deriv (u : ℝ) : HasDerivAt m0 (exp u - 1) u := by
  exact ((Real.hasDerivAt_exp u).sub_const 1).sub (hasDerivAt_id' u)

theorem m1_deriv (u : ℝ) : HasDerivAt m1 (m0 u) u := by
  convert (m0_deriv u).sub (((hasDerivAt_id' u).pow 2).div_const 2) using 1
  unfold m0
  ring

theorem m1_strict : StrictMonoOn m1 (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ))
    (fun x _ => (m1_deriv x).continuousAt.continuousWithinAt)
  intro x hx
  rw [interior_Ici] at hx
  rw [(m1_deriv x).deriv]
  exact m0_pos hx

theorem m1_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ m1 u := by
  simpa only [m1_zero] using m1_strict.monotoneOn (left_mem_Ici) hu hu

def density (a u : ℝ) : ℝ := a / 2 * m0 u
def kineticPressure (a u : ℝ) : ℝ := a / 2 * m1 u

@[simp] theorem density_zero (a : ℝ) : density a 0 = 0 := by simp [density]

theorem density_deriv (a u : ℝ) :
    HasDerivAt (density a) (a / 2 * (exp u - 1)) u :=
  (m0_deriv u).const_mul _

theorem kineticPressure_deriv (a u : ℝ) :
    HasDerivAt (kineticPressure a) (density a u) u :=
  (m1_deriv u).const_mul _

variable {a θ z s u : ℝ}

theorem denom_pos (hu : 0 < u) : 0 < exp u - 1 := by
  linarith [Real.add_one_lt_exp hu.ne']

theorem density_strict (ha : 0 < a) : StrictMonoOn (density a) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ))
    (fun x _ => (density_deriv a x).continuousAt.continuousWithinAt)
  intro x hx
  rw [interior_Ici] at hx
  rw [(density_deriv a x).deriv]
  exact mul_pos (by positivity) (denom_pos hx)

theorem density_quadratic (ha : 0 < a) (hu : 0 ≤ u) :
    a / 4 * u ^ 2 ≤ density a u := by
  have hm := m1_nonneg hu
  unfold m1 at hm
  unfold density
  nlinarith [mul_nonneg ha.le hm]

theorem exists_level (ha : 0 < a) (hz : 0 ≤ z) :
    ∃ t : ℝ, 0 ≤ t ∧ density a t = z := by
  let b := √(4 * z / a)
  have hp : 0 ≤ b := Real.sqrt_nonneg _
  have hb : z ≤ density a b := by
    apply le_trans _ (density_quadratic ha hp)
    dsimp [b]
    rw [Real.sq_sqrt (by positivity)]
    apply le_of_eq
    field_simp
  have hc : ContinuousOn (density a) (Icc 0 b) :=
    fun t _ => (density_deriv a t).continuousAt.continuousWithinAt
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hp hc
    (show z ∈ Icc (density a 0) (density a b) from ⟨by simpa, hb⟩)
  exact ⟨t, ht.1, he⟩

/-- The inverse level in (1.1), extended by zero off the physical range. -/
def U (a z : ℝ) : ℝ :=
  if h : 0 < a ∧ 0 ≤ z then Classical.choose (exists_level h.1 h.2) else 0

theorem U_spec (ha : 0 < a) (hz : 0 ≤ z) : 0 ≤ U a z ∧ density a (U a z) = z := by
  rw [U, dif_pos (And.intro ha hz)]
  exact Classical.choose_spec (exists_level ha hz)

theorem density_U (ha : 0 < a) (hz : 0 ≤ z) : density a (U a z) = z :=
  (U_spec ha hz).2

theorem U_unique (ha : 0 < a) (hz : 0 ≤ z) (hu : 0 ≤ u) (he : density a u = z) :
    U a z = u :=
  (density_strict ha).injOn (U_spec ha hz).1 hu ((density_U ha hz).trans he.symm)

theorem U_zero (ha : 0 < a) : U a 0 = 0 :=
  U_unique ha le_rfl le_rfl (density_zero a)

theorem U_pos (ha : 0 < a) (hz : 0 < z) : 0 < U a z := by
  apply ((density_strict ha).lt_iff_lt (left_mem_Ici) (U_spec ha hz.le).1).mp
  rwa [density_zero, density_U ha hz.le]

theorem U_continuousOn (ha : 0 < a) : ContinuousOn (U a) (Ici 0) := by
  intro x hx
  have hux := (U_spec ha hx).1
  apply tendsto_order.mpr
  constructor
  · intro l hl
    by_cases h : 0 ≤ l
    · have hlt : density a l < x := by
        simpa only [density_U ha hx] using (density_strict ha) h hux hl
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hlt)]
        with y hy hyl
      apply ((density_strict ha).lt_iff_lt h (U_spec ha hy).1).mp
      rwa [density_U ha hy]
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact lt_of_lt_of_le (lt_of_not_ge h) (U_spec ha hy).1
  · intro b hb
    have h : 0 ≤ b := le_trans hux hb.le
    have hlt : x < density a b := by
      simpa only [density_U ha hx] using (density_strict ha) hux h hb
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hlt)]
      with y hy hyb
    apply ((density_strict ha).lt_iff_lt (U_spec ha hy).1 h).mp
    rwa [density_U ha hy]

theorem U_deriv (ha : 0 < a) (hz : 0 < z) :
    HasDerivAt (U a) ((a / 2 * (exp (U a z) - 1))⁻¹) z := by
  apply HasDerivAt.of_local_left_inverse
    ((U_continuousOn ha).continuousAt (Ici_mem_nhds hz))
    (density_deriv a (U a z)) (mul_pos (by positivity) (denom_pos (U_pos ha hz))).ne'
  filter_upwards [Ici_mem_nhds hz] with y hy
  exact density_U ha hy

def P (a z : ℝ) : ℝ := kineticPressure a (U a z)
def slope (a z : ℝ) : ℝ := m0 (U a z) / (exp (U a z) - 1)
def pressure (a θ s : ℝ) : ℝ := θ ^ 2 * P a (s / θ)
def r (a θ s : ℝ) : ℝ := slope a (s / θ)
def F (a θ s : ℝ) : ℝ := θ * s * U a (s / θ) - pressure a θ s

theorem P_eq (ha : 0 < a) (hz : 0 ≤ z) : P a z = z - a / 4 * (U a z) ^ 2 := by
  have he := density_U ha hz
  unfold density at he
  unfold P kineticPressure m1
  linarith

theorem slope_eq (ha : 0 < a) (hz : 0 < z) :
    slope a z = 1 - U a z / (exp (U a z) - 1) := by
  have h := (denom_pos (U_pos ha hz)).ne'
  unfold slope m0
  field_simp

theorem slope_bounds (ha : 0 < a) (hz : 0 < z) :
    0 < slope a z ∧ slope a z < 1 := by
  have hu := U_pos ha hz
  refine ⟨div_pos (m0_pos hu) (denom_pos hu), ?_⟩
  rw [slope_eq ha hz]
  exact sub_lt_self _ (div_pos hu (denom_pos hu))

theorem U_deriv_eq (ha : 0 < a) (hz : 0 < z) :
    HasDerivAt (U a) (slope a z / z) z := by
  have he := density_U ha hz.le
  unfold density at he
  have hd := (denom_pos (U_pos ha hz)).ne'
  convert U_deriv ha hz using 1
  unfold slope
  field_simp
  linarith

theorem P_deriv (ha : 0 < a) (hz : 0 < z) :
    HasDerivAt (P a) (slope a z) z := by
  have hd := (kineticPressure_deriv a (U a z)).comp z (U_deriv_eq ha hz)
  rw [density_U ha hz.le, mul_div_cancel₀ _ hz.ne'] at hd
  exact hd

theorem pressure_deriv (ha : 0 < a) (hθ : 0 < θ) (hs : 0 < s) :
    HasDerivAt (pressure a θ) (θ * r a θ s) s := by
  have hd := (P_deriv ha (div_pos hs hθ)).comp s ((hasDerivAt_id' s).div_const θ)
  convert hd.const_mul (θ ^ 2) using 1
  unfold r
  field_simp

theorem enthalpy_deriv (ha : 0 < a) (hθ : 0 < θ) (hs : 0 < s) :
    HasDerivAt (fun t => θ * U a (t / θ)) (θ * r a θ s / s) s := by
  have hd := (U_deriv_eq ha (div_pos hs hθ)).comp s ((hasDerivAt_id' s).div_const θ)
  convert hd.const_mul θ using 1
  unfold r
  field_simp

theorem F_deriv (ha : 0 < a) (hθ : 0 < θ) (hs : 0 < s) :
    HasDerivAt (F a θ) (θ * U a (s / θ)) s := by
  have hd := ((hasDerivAt_id' s).mul (enthalpy_deriv ha hθ hs)).sub
    (pressure_deriv ha hθ hs)
  convert hd using 1
  · ext t
    simp only [F, Pi.sub_apply, Pi.mul_apply]
    ring
  · field_simp
    ring

theorem F_second (ha : 0 < a) (hθ : 0 < θ) (hs : 0 < s) :
    HasDerivAt (deriv (F a θ)) (θ * r a θ s / s) s := by
  apply (enthalpy_deriv ha hθ hs).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs] with t ht
  exact (F_deriv ha hθ ht).deriv

theorem F_zero (ha : 0 < a) (θ : ℝ) : F a θ 0 = 0 := by
  simp [F, pressure, P, kineticPressure, U_zero ha]

/-- Pointwise lower bound with the full coefficient θ in front of s log s. -/
theorem F_lower (ha : 0 < a) (hθ : 0 < θ) (hs : 0 ≤ s) :
    θ * s * Real.log s + θ * (Real.log (2 / (a * θ)) - 1) * s ≤ F a θ s := by
  rcases hs.eq_or_lt with he | hp
  · subst s
    simp [F_zero ha]
  have hu := U_pos ha (div_pos hp hθ)
  have hz := density_U ha (div_pos hp hθ).le
  unfold density m0 at hz
  have hl : Real.log s + Real.log (2 / (a * θ)) ≤ U a (s / θ) := by
    rw [← Real.log_mul hp.ne' (by positivity)]
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    have he : s * (2 / (a * θ)) = exp (U a (s / θ)) - 1 - U a (s / θ) := by
      field_simp at hz ⊢
      linarith
    linarith
  have hP : pressure a θ s ≤ θ * s := by
    unfold pressure
    rw [P_eq ha (div_pos hp hθ).le]
    calc
      _ ≤ θ ^ 2 * (s / θ) := by gcongr; exact sub_le_self _ (by positivity)
      _ = θ * s := by field_simp
  unfold F
  linarith [mul_le_mul_of_nonneg_left hl (mul_pos hθ hp).le]


/-- Derivative of the pressure slope in the dimensionless kinetic variable. -/
def slopeRate (u : ℝ) : ℝ := (exp u * (u - 1) + 1) / (exp u - 1) ^ 2

theorem slopeRate_pos (hu : 0 < u) : 0 < slopeRate u := by
  apply div_pos _ (pow_pos (denom_pos hu) 2)
  have he := mul_lt_mul_of_pos_left (Real.add_one_lt_exp (neg_ne_zero.mpr hu.ne'))
    (exp_pos u)
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at he
  linarith

theorem slope_deriv (ha : 0 < a) (hz : 0 < z) :
    HasDerivAt (slope a) (slopeRate (U a z) * (slope a z / z)) z := by
  have hd : HasDerivAt (fun x => m0 x / (exp x - 1)) (slopeRate (U a z)) (U a z) := by
    have hu := U_pos ha hz
    convert (m0_deriv (U a z)).fun_div
      ((Real.hasDerivAt_exp (U a z)).sub_const 1) (denom_pos hu).ne' using 1
    unfold slopeRate m0
    ring
  exact hd.comp z (U_deriv_eq ha hz)

theorem r_deriv (ha : 0 < a) (hθ : 0 < θ) (hs : 0 < s) :
    HasDerivAt (r a θ) (slopeRate (U a (s / θ)) * (r a θ s / s)) s := by
  have hd := (slope_deriv ha (div_pos hs hθ)).comp s ((hasDerivAt_id' s).div_const θ)
  convert hd using 1
  unfold r
  field_simp


section Vacuum

/-! The three low-order Taylor coefficients are obtained from the exponential
remainder theorem, then transported to the density variable via the inverse. -/

theorem exp_vacuum : Tendsto (fun u : ℝ => (exp u - 1) / u) (𝓝[>] 0) (𝓝 1) := by
  have ht := (Real.exp_sub_sum_range_succ_isLittleO_pow 1).tendsto_div_nhds_zero
  have h := (ht.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).add_const (1 : ℝ)
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp : 0 < x := hx
  norm_num [Finset.sum_range_succ, Nat.factorial]
  field_simp
  ring

theorem m0_vacuum : Tendsto (fun u => m0 u / u ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have ht := (Real.exp_sub_sum_range_succ_isLittleO_pow 2).tendsto_div_nhds_zero
  have h := (ht.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).add_const (1 / 2 : ℝ)
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp : 0 < x := hx
  norm_num [Finset.sum_range_succ, Nat.factorial, m0]
  field_simp
  ring

theorem m1_vacuum : Tendsto (fun u => m1 u / u ^ 3) (𝓝[>] 0) (𝓝 (1 / 6)) := by
  have ht := (Real.exp_sub_sum_range_succ_isLittleO_pow 3).tendsto_div_nhds_zero
  have h := (ht.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).add_const (1 / 6 : ℝ)
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp : 0 < x := hx
  norm_num [Finset.sum_range_succ, Nat.factorial, m1, m0]
  field_simp
  ring

theorem U_tendsto_zero (ha : 0 < a) : Tendsto (U a) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : ContinuousWithinAt (U a) (Ioi 0) 0 :=
      (U_continuousOn ha 0 left_mem_Ici).mono Ioi_subset_Ici_self
    unfold ContinuousWithinAt at hc
    rwa [U_zero ha] at hc
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact U_pos ha hx

/-- The density parametrization behaves as U ~ 2 √(z/a) at vacuum. -/
theorem U_vacuum (ha : 0 < a) :
    Tendsto (fun x => U a x / √(x / a)) (𝓝[>] 0) (𝓝 2) := by
  have h := ((m0_vacuum.comp (U_tendsto_zero ha)).div_const (2 : ℝ)).sqrt
  have hr : √((1 / 2 : ℝ) / 2) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) / 2 = (1 / 2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [hr] at h
  have hh := h.inv₀ (by norm_num)
  rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp : 0 < x := hx
  have hu := U_pos ha hp
  have hz := density_U ha hp.le
  unfold density at hz
  have he : m0 (U a x) / U a x ^ 2 / 2 = x / a / U a x ^ 2 := by
    field_simp
    linarith
  change (√(m0 (U a x) / U a x ^ 2 / 2))⁻¹ = _
  rw [he, Real.sqrt_div (by positivity), Real.sqrt_sq hu.le, inv_div]

theorem slope_vacuum (ha : 0 < a) :
    Tendsto (fun x => slope a x / √(x / a)) (𝓝[>] 0) (𝓝 1) := by
  have hu := U_tendsto_zero ha
  have h := (((m0_vacuum.comp hu).div (exp_vacuum.comp hu) (by norm_num))).mul
    (U_vacuum ha)
  norm_num at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp : 0 < x := hx
  have hux := U_pos ha hp
  have he := denom_pos hux
  simp only [slope]
  field_simp

/-- The corrected planar pressure prefactor from (2.2), with z^(3/2) written z√z. -/
theorem P_vacuum (ha : 0 < a) :
    Tendsto (fun x => P a x / (x * √x)) (𝓝[>] 0) (𝓝 (2 / (3 * √a))) := by
  have h := (m1_vacuum.comp (U_tendsto_zero ha)).mul ((U_vacuum ha).pow 3)
  have he := (h.const_mul (a / 2)).div_const (√a ^ 3)
  have hp : 0 < √a := Real.sqrt_pos.mpr ha
  have hval : a / 2 * (1 / 6 * (2 : ℝ)^3) / √a ^ 3 = 2 / (3 * √a) := by
    have hh := Real.sq_sqrt ha.le
    field_simp
    nlinarith
  rw [hval] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : 0 < x := hx
  have hu := U_pos ha hx0
  have hsqrt := Real.sqrt_pos.mpr hx0
  simp only [Function.comp_apply, P, kineticPressure, Real.sqrt_div hx0.le]
  field_simp
  rw [Real.sq_sqrt hx0.le]

theorem slopeRate_vacuum :
    Tendsto slopeRate (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have h := (exp_vacuum.sub m0_vacuum).div (exp_vacuum.pow 2) (by norm_num)
  norm_num at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp : 0 < x := hx
  have hden := denom_pos hp
  simp only [Pi.div_apply]
  unfold slopeRate m0
  field_simp
  ring

end Vacuum


section VacuumConsequences

private theorem id_zero : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

private theorem scale_zero (hθ : 0 < θ) :
    Tendsto (fun s : ℝ => s / θ) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [zero_div] using id_zero.div_const θ
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact div_pos hx hθ

theorem r_deriv_vacuum (ha : 0 < a) (hθ : 0 < θ) :
    Tendsto (fun s => deriv (r a θ) s * √(a * θ * s)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have ht := (slopeRate_vacuum.comp (U_tendsto_zero ha)).mul (slope_vacuum ha)
  rw [mul_one] at ht
  apply (ht.comp (scale_zero hθ)).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp : 0 < x := hx
  rw [(r_deriv ha hθ hp).deriv]
  simp only [Function.comp_apply, r, Real.sqrt_div (div_pos hp hθ).le, Real.sqrt_div hp.le,
    Real.sqrt_mul (mul_pos ha hθ).le, Real.sqrt_mul ha.le]
  field_simp
  rw [Real.sq_sqrt hp.le]
  ring

theorem P_zero (ha : 0 < a) : P a 0 = 0 := by
  simp [P, U_zero ha, kineticPressure]

private theorem zero_slope {f : ℝ → ℝ} (hf : f 0 = 0) :
    _root_.slope f 0 = fun x => f x / x := by
  ext x
  simp only [slope_def_field, hf, sub_zero]

theorem P_deriv_zero (ha : 0 < a) : HasDerivAt (P a) 0 0 := by
  apply hasDerivAt_iff_tendsto_slope_left_right.mpr
  simp only [zero_slope (P_zero ha)]
  constructor
  · apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hu : U a x = 0 := by simp [U, not_le.mpr (show x < 0 from hx)]
    simp [P, hu, kineticPressure]
  · have h : Tendsto (fun x : ℝ => √x) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.sqrt_zero] using id_zero.sqrt
    have hlim := (P_vacuum ha).mul h
    rw [mul_zero] at hlim
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hp : 0 < x := hx
    field_simp

theorem F_deriv_zero (ha : 0 < a) (hθ : 0 < θ) : HasDerivAt (F a θ) 0 0 := by
  apply hasDerivAt_iff_tendsto_slope_left_right.mpr
  simp only [zero_slope (F_zero ha θ)]
  constructor
  · apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hneg : x / θ < 0 := div_neg_of_neg_of_pos hx hθ
    have hu : U a (x / θ) = 0 := by simp [U, not_le.mpr hneg]
    simp [F, pressure, P, hu, kineticPressure]
  · have hu := (U_tendsto_zero ha).mono_right nhdsWithin_le_nhds
    have hp := (hasDerivAt_iff_tendsto_slope_left_right.mp (P_deriv_zero ha)).2
    simp only [zero_slope (P_zero ha)] at hp
    have hlim := ((hu.sub hp).const_mul θ).comp (scale_zero hθ)
    simp only [sub_zero, mul_zero] at hlim
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : 0 < x := hx
    simp only [Function.comp_apply, F, pressure]
    field_simp

/-- An explicit modulus for the positive-density lower bound on F''. -/
theorem F_second_lower {L : ℝ} (ha : 0 < a) (hθ : 0 < θ) (hs : 0 < s) (hL : s ≤ L) :
    0 < 2 / (a * (exp (U a (L / θ)) - 1)) ∧
    2 / (a * (exp (U a (L / θ)) - 1)) ≤ deriv (deriv (F a θ)) s := by
  have hL0 := div_pos (hs.trans_le hL) hθ
  have hz := div_pos hs hθ
  have he := denom_pos (U_pos ha hz)
  have he' := denom_pos (U_pos ha hL0)
  have hu : U a (s / θ) ≤ U a (L / θ) := by
    apply ((density_strict ha).le_iff_le (U_spec ha hz.le).1 (U_spec ha hL0.le).1).mp
    rw [density_U ha hz.le, density_U ha hL0.le]
    gcongr
  refine ⟨by positivity, ?_⟩
  rw [(F_second ha hθ hs).deriv]
  calc
    _ ≤ 2 / (a * (exp (U a (s / θ)) - 1)) := by gcongr
    _ = _ := by
      have eq := density_U ha hz.le
      unfold density at eq
      unfold r slope
      field_simp at eq ⊢
      linarith

end VacuumConsequences


section HighDensity

theorem U_atTop (ha : 0 < a) : Tendsto (U a) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  let c := max b 0
  have hc : 0 ≤ c := le_max_right _ _
  filter_upwards [eventually_ge_atTop (density a c), eventually_ge_atTop (0 : ℝ)] with x he hx
  apply le_trans (le_max_left b 0)
  apply ((density_strict ha).le_iff_le hc (U_spec ha hx).1).mp
  rwa [density_U ha hx]

theorem m0_atTop : Tendsto (fun u => m0 u / exp u) atTop (𝓝 1) := by
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    Real.tendsto_exp_neg_atTop_nhds_zero).sub (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
  simp only [sub_zero, pow_one] at h
  apply h.congr
  intro x
  have he := exp_pos x
  unfold m0
  rw [Real.exp_neg]
  field_simp

theorem m1_atTop : Tendsto (fun u => m1 u / exp u) atTop (𝓝 1) := by
  have h := m0_atTop.sub ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).div_const 2)
  rw [zero_div, sub_zero] at h
  apply h.congr
  intro x
  have he := exp_pos x
  unfold m1
  rw [Real.exp_neg]
  field_simp

theorem P_atTop (ha : 0 < a) : Tendsto (fun x => P a x / x) atTop (𝓝 1) := by
  have h := (m1_atTop.div m0_atTop (by norm_num)).comp (U_atTop ha)
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hm := m0_pos (U_pos ha hx)
  have he := exp_pos (U a x)
  have e := density_U ha hx.le
  unfold density at e
  simp only [Function.comp_apply, Pi.div_apply, P, kineticPressure]
  field_simp
  nlinarith [congrArg (fun z => z * m1 (U a x)) e]

theorem slope_atTop (ha : 0 < a) : Tendsto (slope a) atTop (𝓝 1) := by
  have hbase := (tendsto_const_nhds (x := (1 : ℝ))).sub
    Real.tendsto_exp_neg_atTop_nhds_zero
  rw [sub_zero] at hbase
  have h := (m0_atTop.div hbase (by norm_num)).comp (U_atTop ha)
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_apply, Pi.div_apply, slope, Real.exp_neg]
  rw [show 1 - (exp (U a x))⁻¹ = (exp (U a x) - 1) / exp (U a x) by
        rw [sub_div, div_self (exp_pos _).ne', one_div]]
  exact div_div_div_cancel_right₀ (exp_pos _).ne' _ _

theorem U_log_asymptotic (ha : 0 < a) (hθ : 0 < θ) :
    Tendsto (fun s => U a (s / θ) - Real.log s) atTop (𝓝 (Real.log (2 / (a * θ)))) := by
  have ht := (U_atTop ha).comp (tendsto_id.atTop_div_const hθ)
  have h := (tendsto_const_nhds (x := (2 / (a * θ)))).div (m0_atTop.comp ht) (by norm_num)
  rw [div_one] at h
  apply (h.log (by positivity)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hz := div_pos hx hθ
  have he := exp_pos (U a (x / θ))
  have hm := m0_pos (U_pos ha hz)
  have hd := density_U ha hz.le
  unfold density at hd
  have heq : 2 / (a * θ) / (m0 (U a (x / θ)) / exp (U a (x / θ))) =
      exp (U a (x / θ)) / x := by
    field_simp at hd ⊢
    nlinarith [congrArg (fun t => t * exp (U a (x / θ))) hd]
  simp only [Function.comp_apply, Pi.div_apply, id_eq, heq,
    Real.log_div he.ne' hx.ne', Real.log_exp]

/-- Sharp linear correction to the s log s law. -/
theorem F_asymptotic (ha : 0 < a) (hθ : 0 < θ) :
    Tendsto (fun s => F a θ s / s - θ * Real.log s) atTop
      (𝓝 (θ * (Real.log (2 / (a * θ)) - 1))) := by
  have h := ((U_log_asymptotic ha hθ).sub
    ((P_atTop ha).comp (tendsto_id.atTop_div_const hθ))).const_mul θ
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  simp only [Function.comp_apply, id_eq, F, pressure]
  field_simp
  ring

end HighDensity


section UniformConvexity

variable {K x y : ℝ}

/-- The modulus in the supporting parabola for F on [0,K]. -/
def curvature (a θ K : ℝ) : ℝ := 1 / (a * (exp (U a (K / θ)) - 1))

theorem curvature_pos (ha : 0 < a) (hθ : 0 < θ) (hK : 0 < K) :
    0 < curvature a θ K :=
  div_pos one_pos (mul_pos ha (denom_pos (U_pos ha (div_pos hK hθ))))

theorem F_continuousOn (ha : 0 < a) (hθ : 0 < θ) (K : ℝ) :
    ContinuousOn (F a θ) (Icc 0 K) := by
  intro t ht
  rcases ht.1.eq_or_lt with h | h
  · subst t
    exact (F_deriv_zero ha hθ).continuousAt.continuousWithinAt
  exact (F_deriv ha hθ h).continuousAt.continuousWithinAt

theorem enthalpy_continuousOn (ha : 0 < a) (hθ : 0 < θ) (K : ℝ) :
    ContinuousOn (fun s => θ * U a (s / θ)) (Icc 0 K) := by
  have hc : ContinuousOn (fun s : ℝ => s / θ) (Icc 0 K) := by fun_prop
  have ht : MapsTo (fun s : ℝ => s / θ) (Icc 0 K) (Ici 0) :=
    fun _ hs => div_nonneg hs.1 hθ.le
  exact continuousOn_const.mul ((U_continuousOn ha).comp hc ht)

/-- Pointwise inequality used to upgrade weak convergence of the density at moving
times to strong convergence. Both endpoints may lie in vacuum. -/
theorem F_support (ha : 0 < a) (hθ : 0 < θ) (hx : x ∈ Icc 0 K) (hy : y ∈ Icc 0 K) :
    curvature a θ K * (y - x)^2 ≤
      F a θ y - F a θ x - (θ * U a (x / θ)) * (y - x) := by
  let c := curvature a θ K
  let G (t : ℝ) := F a θ t - c * t ^ 2
  let H (t : ℝ) := θ * U a (t / θ) - 2 * c * t
  have hg : ContinuousOn G (Icc 0 K) :=
    (F_continuousOn ha hθ K).sub (by fun_prop)
  have hh : ContinuousOn H (Icc 0 K) :=
    (enthalpy_continuousOn ha hθ K).sub (by fun_prop)
  have dg (t : ℝ) (ht : 0 < t) : HasDerivAt G (H t) t := by
    convert (F_deriv ha hθ ht).sub (((hasDerivAt_id' t).pow 2).const_mul c) using 1
    unfold H
    ring
  have dh (t : ℝ) (ht : 0 < t) :
      HasDerivAt H (θ * r a θ t / t - 2 * c) t := by
    convert (enthalpy_deriv ha hθ ht).sub ((hasDerivAt_id' t).const_mul (2 * c)) using 1
    ring
  have hmono : MonotoneOn H (Icc 0 K) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 K) hh
    · rw [interior_Icc]
      exact fun t ht => (dh t ht.1).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(dh t ht.1).deriv]
      have h := (F_second_lower ha hθ ht.1 ht.2.le).2
      rw [(F_second ha hθ ht.1).deriv] at h
      unfold c curvature
      rw [← mul_div_assoc, mul_one]
      exact sub_nonneg.mpr h
  rcases lt_trichotomy x y with hlt | heq | hgt
  · obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope G H hlt
      (hg.mono (Icc_subset_Icc hx.1 hy.2))
      (fun z hz => dg z (lt_of_le_of_lt hx.1 hz.1))
    have h := hmono hx (show t ∈ Icc 0 K from
      ⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩) ht.1.le
    rw [he] at h
    have hh' := (le_div_iff₀ (sub_pos.mpr hlt)).mp h
    unfold G H c at hh'
    linarith
  · subst y
    simp
  · obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope G H hgt
      (hg.mono (Icc_subset_Icc hy.1 hx.2))
      (fun z hz => dg z (lt_of_le_of_lt hy.1 hz.1))
    have h := hmono (show t ∈ Icc 0 K from
      ⟨hy.1.trans ht.1.le, ht.2.le.trans hx.2⟩) hx ht.2.le
    rw [he] at h
    have hh' := (div_le_iff₀ (sub_pos.mpr hgt)).mp h
    unfold G H c at hh'
    linarith

end UniformConvexity

section Comparison

variable {a θ K : ℝ}

/-- Positive continuous quantities with a positive right limit at vacuum
are bounded above and bounded away from zero on every bounded density range. -/
private theorem bound_by_extension {g : ℝ → ℝ} {v : ℝ}
    (hK : 0 < K) (hv : 0 < v) (hg : ∀ s : ℝ, 0 < s → 0 < g s)
    (hc : ∀ s : ℝ, 0 < s → ContinuousAt g s) (ht : Tendsto g (𝓝[>] 0) (𝓝 v)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s ∈ Ioc 0 K, c ≤ g s ∧ g s ≤ C := by
  let G (x : ℝ) := if x = 0 then v else g x
  have hp (x : ℝ) (hx : x ∈ Icc 0 K) : 0 < G x := by
    rcases hx.1.eq_or_lt with h | h
    · subst x
      simpa only [G, if_true] using hv
    simpa only [G, if_neg h.ne'] using hg x h
  have hcont : ContinuousOn G (Ici 0) := by
    intro x hx
    rcases (show 0 ≤ x from hx).eq_or_lt with he | h
    · subst x
      rw [← Ioi_insert, continuousWithinAt_insert_self, ContinuousWithinAt,
        show G 0 = v by simp [G]]
      apply ht.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [G, if_neg (show 0 < x from hx).ne']
    apply ContinuousAt.continuousWithinAt
    apply (hc x h).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with y hy
    simp only [G, if_neg (show 0 < y from hy).ne']
  have hb : ContinuousOn G (Icc 0 K) := hcont.mono Icc_subset_Ici_self
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hK.le) hb
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hK.le) hb
  refine ⟨G x, G y, hp x hx, hp y hy, ?_⟩
  intro s hs
  have hk : s ∈ Icc 0 K := ⟨hs.1.le, hs.2⟩
  rw [← show G s = g s by simp [G, hs.1.ne']]
  exact ⟨hmin hk, hmax hk⟩

/-- Two-sided comparisons of r and r' with their respective vacuum powers, (2.3). -/
theorem r_comparison (ha : 0 < a) (hθ : 0 < θ) (hK : 0 < K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s ∈ Ioc 0 K,
      c * √s ≤ r a θ s ∧ r a θ s ≤ C * √s ∧
      c / √s ≤ deriv (r a θ) s ∧ deriv (r a θ) s ≤ C / √s := by
  have hr (s : ℝ) (hs : 0 < s) : 0 < r a θ s := (slope_bounds ha (div_pos hs hθ)).1
  have hd (s : ℝ) (hs : 0 < s) : 0 < deriv (r a θ) s := by
    rw [(r_deriv ha hθ hs).deriv]
    exact mul_pos (slopeRate_pos (U_pos ha (div_pos hs hθ))) (div_pos (hr s hs) hs)
  have hc (s : ℝ) (hs : 0 < s) : ContinuousAt (deriv (r a θ)) s := by
    have hu : ContinuousAt (fun x => U a (x / θ)) s := by
      have htemp := (U_deriv ha (div_pos hs hθ)).comp s ((hasDerivAt_id' s).div_const θ)
      exact htemp.continuousAt
    have he := (denom_pos (U_pos ha (div_pos hs hθ))).ne'
    have hq : ContinuousAt (fun x => slopeRate (U a (x / θ))) s := by
      unfold slopeRate
      exact ((hu.rexp.mul (hu.sub continuousAt_const)).add continuousAt_const).div
        ((hu.rexp.sub continuousAt_const).pow 2) (pow_ne_zero 2 he)
    apply (hq.mul ((r_deriv ha hθ hs).continuousAt.div continuousAt_id hs.ne')).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hs] with t ht using (r_deriv ha hθ ht).deriv
  have hv : Tendsto (fun s => r a θ s / √s) (𝓝[>] 0) (𝓝 (1 / √(a * θ))) := by
    apply (((slope_vacuum ha).comp (scale_zero hθ)).div_const (√(a * θ))).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : 0 < x := hx
    simp only [Function.comp_apply, r, Real.sqrt_div (div_pos hx0 hθ).le, Real.sqrt_div hx0.le,
      Real.sqrt_mul ha.le]
    field_simp
  have hv' : Tendsto (fun s => deriv (r a θ) s * √s) (𝓝[>] 0)
      (𝓝 ((1 / 2) / √(a * θ))) := by
    apply ((r_deriv_vacuum ha hθ).div_const (√(a * θ))).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.sqrt_mul (mul_pos ha hθ).le]
    field_simp
  obtain ⟨c, C, hcp, hCp, H⟩ := bound_by_extension hK (by positivity)
    (fun s hs => div_pos (hr s hs) (Real.sqrt_pos.mpr hs))
    (fun s hs => (r_deriv ha hθ hs).continuousAt.div continuousAt_id.sqrt
      (Real.sqrt_pos.mpr hs).ne') hv
  obtain ⟨b, B, hbp, hBp, J⟩ := bound_by_extension hK (by positivity)
    (fun s hs => mul_pos (hd s hs) (Real.sqrt_pos.mpr hs))
    (fun s hs => (hc s hs).mul continuousAt_id.sqrt) hv'
  refine ⟨min c b, max C B, lt_min hcp hbp, lt_max_of_lt_left hCp, ?_⟩
  intro s hs
  have hp := Real.sqrt_pos.mpr hs.1
  exact ⟨(le_div_iff₀ hp).mp ((min_le_left _ _).trans (H s hs).1),
    (div_le_iff₀ hp).mp ((H s hs).2.trans (le_max_left _ _)),
    (div_le_iff₀ hp).mpr ((min_le_right _ _).trans (J s hs).1),
    (le_div_iff₀ hp).mpr ((J s hs).2.trans (le_max_right _ _))⟩

end Comparison

end MichieKing.Pressure

end
