import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Removing the entropy-test regularization at vacuum (§3.1)

The test with curvature d/(m+h) is assumed in integrated form on a fixed
space-time slab. The proof removes h and establishes finiteness of the
limiting dissipation by monotone convergence in the extended nonnegative
reals. No prior integrability of |J|²/m is assumed.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology

namespace MichieKing.Balance

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Monotone convergence when finiteness is known only through the
convergence of the integrals of the approximants. -/
theorem finite_mct {f : ℕ → X → ℝ} {F : X → ℝ} {b : ℝ}
    (hi : ∀ j, Integrable (f j) μ) (hn : ∀ j, 0 ≤ᵐ[μ] f j)
    (hm : ∀ᵐ x ∂μ, Monotone fun j => f j x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (F x)))
    (hs : AEStronglyMeasurable F μ) (hF : 0 ≤ᵐ[μ] F)
    (hb : Tendsto (fun j => ∫ x, f j x ∂μ) atTop (𝓝 b)) :
    Integrable F μ ∧ ∫ x, F x ∂μ = b := by
  have hc : Tendsto (fun j => ∫⁻ x, ENNReal.ofReal (f j x) ∂μ)
      atTop (𝓝 (∫⁻ x, ENNReal.ofReal (F x) ∂μ)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun j => (hi j).aemeasurable.ennreal_ofReal) ?_ ?_
    · filter_upwards [hm] with x hx j k hjk using ENNReal.ofReal_le_ofReal (hx hjk)
    · filter_upwards [ht] with x hx using ENNReal.tendsto_ofReal hx
  have hlim : Tendsto (fun j => ∫⁻ x, ENNReal.ofReal (f j x) ∂μ)
      atTop (𝓝 (ENNReal.ofReal b)) :=
    (ENNReal.tendsto_ofReal hb).congr fun j =>
      ofReal_integral_eq_lintegral_ofReal (hi j) (hn j)
  have hiF : Integrable F μ := by
    refine ⟨hs, (hasFiniteIntegral_iff_ofReal hF).mpr ?_⟩
    rw [tendsto_nhds_unique hc hlim]
    exact ENNReal.ofReal_lt_top
  exact ⟨hiF, tendsto_nhds_unique
    (integral_tendsto_of_tendsto_of_monotone hi hiF hm ht) hb⟩

/-- The spatial chain rule, after taking the inner product with the current. -/
theorem split_test {J gn gv : E} {d m h : ℝ}
    (hp : 0 < m + h) (hJ : J = d • gn - m • gv) :
    inner ℝ J ((d / (m + h)) • gn - gv) =
      ‖J‖ ^ 2 / (m + h) - h / (m + h) * inner ℝ J gv := by
  have hn : ‖J‖ ^ 2 = d * inner ℝ J gn - m * inner ℝ J gv := by
    calc
      _ = inner ℝ J J := (real_inner_self_eq_norm_sq _).symm
      _ = inner ℝ J (d • gn - m • gv) := congrArg (inner ℝ J) hJ
      _ = _ := by rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  rw [hn, inner_sub_right, real_inner_smul_right]
  field_simp
  ring

variable {m : X → ℝ} {h : ℕ → ℝ}

/-- The error created by the positive denominator h. -/
def err (m : X → ℝ) (h : ℝ) (J gv : Lp E 2 μ) (x : X) : ℝ :=
  h / (m x + h) * inner ℝ (J x) (gv x)

/-- This argument uses the L² bounds on the current and potential gradient. -/
theorem error_bound (J gv : Lp E 2 μ) (hm : 0 ≤ᵐ[μ] m)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᵐ x ∂μ, ‖err m δ J gv x‖ ≤ ‖inner ℝ (J x) (gv x)‖ := by
  filter_upwards [hm] with x hx
  have hx' : 0 ≤ m x := hx
  have hp := add_pos_of_nonneg_of_pos hx' hd
  rw [err, norm_mul, Real.norm_of_nonneg (div_nonneg hd.le hp.le)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (div_le_one_of_le₀ (le_add_of_nonneg_left hx') hp.le)

theorem error_meas (J gv : Lp E 2 μ) (hms : AEMeasurable m μ) (δ : ℝ) :
    AEStronglyMeasurable (err m δ J gv) μ := by
  have h₁ := (aemeasurable_const (b := δ)).div (hms.add_const δ)
  exact h₁.aestronglyMeasurable.mul (L2.integrable_inner (𝕜 := ℝ) J gv).1

theorem error_vanishes (J gv : Lp E 2 μ) (hms : AEMeasurable m μ)
    (hm : 0 ≤ᵐ[μ] m) (hv : ∀ᵐ x ∂μ, m x = 0 → J x = 0)
    (hp : ∀ j, 0 < h j) (ht : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, err m (h j) J gv x ∂μ) atTop (𝓝 0) := by
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun j => err m (h j) J gv x) atTop (𝓝 0) := by
    filter_upwards [hv] with x hx
    by_cases hz : m x = 0
    · simp [err, hx hz]
    · have hq := ht.div (ht.const_add (m x)) (by simpa using hz)
      simpa only [err, Pi.div_apply, zero_div, zero_mul] using
        hq.mul_const (inner ℝ (J x) (gv x))
  have hi := (L2.integrable_inner (𝕜 := ℝ) J gv).norm
  simpa only [integral_zero] using
    (tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => (0 : ℝ))
      (fun x => ‖inner ℝ (J x) (gv x)‖)
      (fun j => error_meas J gv hms (h j)) hi
      (fun j => error_bound J gv hm (hp j)) hlim)

/-- The regularized dissipation on the full cylinder. At h = 0 Lean's
real division gives the extension by zero on the vacuum set. -/
def diss (m : X → ℝ) (h : ℝ) (J : Lp E 2 μ) (x : X) : ℝ :=
  ‖J x‖ ^ 2 / (m x + h)

omit [InnerProductSpace ℝ E] in
theorem diss_meas (J : Lp E 2 μ) (hms : AEMeasurable m μ) (δ : ℝ) :
    AEStronglyMeasurable (diss m δ J) μ :=
  ((Lp.memLp J).norm.integrable_sq.aemeasurable.div (hms.add_const δ)).aestronglyMeasurable

omit [InnerProductSpace ℝ E] in
theorem diss_int (J : Lp E 2 μ) (hms : AEMeasurable m μ) (hm : 0 ≤ᵐ[μ] m)
    {δ : ℝ} (hd : 0 < δ) : Integrable (diss m δ J) μ := by
  apply ((Lp.memLp J).norm.integrable_sq.div_const δ).mono' (diss_meas J hms δ)
  filter_upwards [hm] with x hx
  have hx' : 0 ≤ m x := hx
  rw [diss, Real.norm_of_nonneg
    (div_nonneg (sq_nonneg _) (add_nonneg hx' hd.le))]
  exact div_le_div_of_nonneg_left (sq_nonneg _) hd (le_add_of_nonneg_left hx')

omit [InnerProductSpace ℝ E] in
theorem diss_limit (J : Lp E 2 μ) (hms : AEMeasurable m μ)
    (hm : 0 ≤ᵐ[μ] m) (hv : ∀ᵐ x ∂μ, m x = 0 → J x = 0)
    (hp : ∀ j, 0 < h j) (hdec : Antitone h) (ht : Tendsto h atTop (𝓝 0))
    {b : ℝ} (hb : Tendsto (fun j => ∫ x, diss m (h j) J x ∂μ) atTop (𝓝 b)) :
    Integrable (fun x => ‖J x‖ ^ 2 / m x) μ ∧ (∫ x, ‖J x‖ ^ 2 / m x ∂μ) = b := by
  refine finite_mct (fun j => diss_int J hms hm (hp j)) ?_ ?_ ?_ ?_ ?_ hb
  · intro j
    filter_upwards [hm] with x hx
    exact div_nonneg (sq_nonneg _) (add_nonneg hx (hp j).le)
  · filter_upwards [hm] with x hx i j hij
    exact div_le_div_of_nonneg_left (sq_nonneg _) (add_pos_of_nonneg_of_pos hx (hp j))
      (add_le_add (le_refl _) (hdec hij))
  · filter_upwards [hv] with x hx
    by_cases hz : m x = 0
    · simp [diss, hx hz]
    · have hq := (tendsto_const_nhds (x := ‖J x‖ ^ 2)).div (ht.const_add (m x))
        (by simpa using hz)
      simpa only [diss, Pi.div_apply, add_zero] using hq
  · exact ((Lp.memLp J).norm.integrable_sq.aemeasurable.div hms).aestronglyMeasurable
  · filter_upwards [hm] with x hx using div_nonneg (sq_nonneg _) hx

/-- Removal of the regularization in the energy test. The measure μ is
space-time measure on a fixed slab [s,t]. The two scalar endpoint
sequences are the regularized energies, and `cost` is the potential
dissipation (zero for the elliptic equation). The input `tested` is
the integrated weak test with curvature d/(m+hⱼ), before splitting
its gradient. No lower bound on m is required. -/
theorem energy_identity {d : X → ℝ} (J gn gv : Lp E 2 μ)
    (hms : AEMeasurable m μ) (hm : 0 ≤ᵐ[μ] m)
    (hJ : ∀ᵐ x ∂μ, J x = d x • gn x - m x • gv x)
    (hv : ∀ᵐ x ∂μ, m x = 0 → J x = 0)
    (hp : ∀ j, 0 < h j) (hdec : Antitone h) (ht : Tendsto h atTop (𝓝 0))
    {A B : ℕ → ℝ} {a b cost : ℝ}
    (hA : Tendsto A atTop (𝓝 a)) (hB : Tendsto B atTop (𝓝 b))
    (tested : ∀ j, B j +
      (∫ x, inner ℝ (J x) ((d x / (m x + h j)) • gn x - gv x) ∂μ) + cost = A j) :
    Integrable (fun x => ‖J x‖ ^ 2 / m x) μ ∧
      b + (∫ x, ‖J x‖ ^ 2 / m x ∂μ) + cost = a := by
  have he := error_vanishes J gv hms hm hv hp ht
  have hd : Tendsto (fun j => ∫ x, diss m (h j) J x ∂μ) atTop
      (𝓝 (a - b - cost + 0)) := by
    refine (((hA.sub hB).sub_const cost).add he).congr ?_
    intro j
    have hh := tested j
    have heq : (∫ x, inner ℝ (J x) ((d x / (m x + h j)) • gn x - gv x) ∂μ) =
        (∫ x, diss m (h j) J x ∂μ) - (∫ x, err m (h j) J gv x ∂μ) := by
      have hei : Integrable (err m (h j) J gv) μ :=
        (L2.integrable_inner (𝕜 := ℝ) J gv).norm.mono' (error_meas J gv hms _)
          (error_bound J gv hm (hp j))
      rw [← integral_sub (diss_int J hms hm (hp j)) hei]
      apply integral_congr_ae
      filter_upwards [hm, hJ] with x hx hflux
      exact split_test (add_pos_of_nonneg_of_pos hx (hp j)) hflux
    rw [heq] at hh
    linarith
  obtain ⟨hi, hlim⟩ := diss_limit J hms hm hv hp hdec ht hd
  refine ⟨hi, ?_⟩
  rw [hlim]
  ring

end MichieKing.Balance
