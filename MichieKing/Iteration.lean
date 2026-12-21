import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Dyadic moment estimates for the planar Michie--King equation

Section 4 of Stańczy and Bors uses powers p = 2, 4, 8, ... of the density excess.
The main estimate below avoids taking an infinite product.  At the p-th moment
the multiplier C (4p)^8 exactly absorbs the loss C (2p)^8 at the next step.

The final measure-theoretic step uses a finite space and Markov's inequality.
No common exceptional set in the time variable is needed.  The estimates are
conditional on the scalar moment comparison obtained by testing the equation.
-/

noncomputable section
namespace MichieKing.Iteration

open MeasureTheory Filter
open scoped Topology

/-- The moment exponent at step j. -/
def exponent (j : ℕ) : ℕ := 2 ^ (j + 1)

@[simp] theorem exponent_zero : exponent 0 = 2 := rfl

theorem exponent_succ (j : ℕ) : exponent (j + 1) = exponent j * 2 :=
  pow_succ (2 : ℕ) (j + 1)

theorem exponent_pos (j : ℕ) : 0 < exponent j :=
  pow_pos (by decide : (0 : ℕ) < 2) _

theorem exponent_tendsto : Tendsto exponent atTop atTop :=
  (Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)).comp
    (tendsto_add_atTop_nat 1)

/-- The coefficient of the scalar recurrence. -/
def loss (C : ℝ) (j : ℕ) : ℝ := C * (exponent j : ℝ) ^ 8

/-- The compensating factor at the same exponent. -/
def weight (C : ℝ) (j : ℕ) : ℝ := C * (4 * (exponent j : ℝ)) ^ 8

theorem loss_ge_one {C : ℝ} (hC : 1 ≤ C) (j : ℕ) : 1 ≤ loss C j := by
  have hp : (1 : ℝ) ≤ exponent j := by exact_mod_cast exponent_pos j
  exact one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hp)

theorem weight_ge_one {C : ℝ} (hC : 1 ≤ C) (j : ℕ) : 1 ≤ weight C j := by
  have hp : (1 : ℝ) ≤ exponent j := by exact_mod_cast exponent_pos j
  exact one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by linarith))

/-- The exact identity behind the telescoping dyadic estimate. -/
theorem compensation (C : ℝ) (j : ℕ) :
    loss C (j + 1) * weight C (j + 1) = weight C j ^ 2 := by
  unfold loss weight
  rw [exponent_succ, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Uniform moment root bound, with A₀ the majorant for the second moment. -/
def rootBound (C A₀ : ℝ) : ℝ := Real.sqrt (A₀ * (C * 8 ^ 8))

theorem dyadic_invariant {A : ℕ → ℝ} {C : ℝ} (hC : 1 ≤ C)
    (hA : ∀ j, 0 ≤ A j)
    (step : ∀ j, A (j + 1) ≤ C * (exponent (j + 1) : ℝ) ^ 8 * A j ^ 2)
    (j : ℕ) :
    A j * weight C j ≤ rootBound C (A 0) ^ exponent j := by
  induction j with
  | zero =>
    have h₀ := hA 0
    have hc : 0 ≤ C := le_trans zero_le_one hC
    unfold rootBound
    rw [exponent_zero, Real.sq_sqrt (by positivity)]
    norm_num [weight]
  | succ j ih =>
    have hw := (zero_le_one.trans (weight_ge_one hC j))
    calc
      A (j + 1) * weight C (j + 1)
          ≤ (loss C (j + 1) * A j ^ 2) * weight C (j + 1) :=
        mul_le_mul_of_nonneg_right (step j) (zero_le_one.trans (weight_ge_one hC _))
      _ = A j ^ 2 * (loss C (j + 1) * weight C (j + 1)) := by ring
      _ = (A j * weight C j) ^ 2 := by rw [compensation, mul_pow]
      _ ≤ (rootBound C (A 0) ^ exponent j) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (hA j) hw) ih _
      _ = rootBound C (A 0) ^ exponent (j + 1) := by rw [exponent_succ, pow_mul]

theorem dyadic_moment_bound {A : ℕ → ℝ} {C : ℝ} (hC : 1 ≤ C)
    (hA : ∀ j, 0 ≤ A j)
    (step : ∀ j, A (j + 1) ≤ C * (exponent (j + 1) : ℝ) ^ 8 * A j ^ 2)
    (j : ℕ) : A j ≤ rootBound C (A 0) ^ exponent j :=
  (le_mul_of_one_le_right (hA j) (weight_ge_one hC j)).trans
    (dyadic_invariant hC hA step j)

theorem dyadic_root_bound {A : ℕ → ℝ} {C : ℝ} (hC : 1 ≤ C)
    (hA : ∀ j, 0 ≤ A j)
    (step : ∀ j, A (j + 1) ≤ C * (exponent (j + 1) : ℝ) ^ 8 * A j ^ 2)
    (j : ℕ) : A j ^ ((exponent j : ℝ)⁻¹) ≤ rootBound C (A 0) := by
  have hK : 0 ≤ rootBound C (A 0) := Real.sqrt_nonneg _
  have h := Real.rpow_le_rpow (hA j) (dyadic_moment_bound hC hA step j)
    (by positivity : 0 ≤ (exponent j : ℝ)⁻¹)
  rwa [Real.pow_rpow_inv_natCast hK (exponent_pos j).ne'] at h

/-- The interpolation and absorption yielding the eighth-power loss in (4.9).
Here d is the time derivative of the truncated entropy, Y the current truncated
moment, X the gradient term, and M an upper bound for the lower moment. -/
theorem absorb_interpolation {a A B p d X Y M : ℝ}
    (ha : 0 < a) (hA : 1 ≤ A) (hB : 0 ≤ B) (hp : 1 ≤ p) (hY : 0 ≤ Y)
    (diff : d + a * X ≤ A * p ^ 4 * Y + A * p ^ 2)
    (interp : ∀ η : ℝ, 0 < η → Y ≤ η * X + B * (1 + η⁻¹) * M ^ 2) :
    d + Y ≤ (A + 2 * A * B + 4 * A ^ 2 * B / a) * p ^ 8 * (1 + M ^ 2) := by
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hAp := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ (n := 4) hp)
  have h₁ : d + Y + a * X ≤ 2 * A * p ^ 4 * Y + A * p ^ 2 := by
    linarith [le_mul_of_one_le_left hY hAp]
  have h₂ : 2 * A * p ^ 4 * Y ≤ a * X + 2 * A * B * p ^ 4 * M ^ 2 +
      4 * A ^ 2 * B / a * p ^ 8 * M ^ 2 := by
    have hi := interp (a / (2 * A * p ^ 4)) (by positivity)
    refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2 * A * p ^ 4)).trans ?_
    apply le_of_eq
    rw [inv_div]
    field_simp
    ring
  calc
    d + Y ≤ A * p ^ 2 + 2 * A * B * p ^ 4 * M ^ 2 +
        4 * A ^ 2 * B / a * p ^ 8 * M ^ 2 := by linarith
    _ ≤ A * p ^ 8 + 2 * A * B * p ^ 8 * M ^ 2 +
        4 * A ^ 2 * B / a * p ^ 8 * M ^ 2 := by
      gcongr <;> norm_num <;> exact hp
    _ ≤ _ := by
      have h₃ : 0 ≤ A * p ^ 8 * M ^ 2 := by positivity
      have h₄ : 0 ≤ 2 * A * B * p ^ 8 := by positivity
      have h₅ : 0 ≤ 4 * A ^ 2 * B / a * p ^ 8 := by positivity
      linarith

/-- A recursively defined majorant, starting at an upper bound B for the
second moment and for the square of the initial essential supremum. -/
def majorant (C B : ℝ) : ℕ → ℝ
  | 0 => B
  | j + 1 => C * (exponent (j + 1) : ℝ) ^ 8 * majorant C B j ^ 2

theorem majorant_ge_one {C B : ℝ} (hC : 1 ≤ C) (hB : 1 ≤ B) (j : ℕ) :
    1 ≤ majorant C B j := by
  induction j with
  | zero => exact hB
  | succ j ih =>
    exact one_le_mul_of_one_le_of_one_le (loss_ge_one hC _) (one_le_pow₀ ih)

theorem majorant_initial {C B H : ℝ} (hC : 1 ≤ C) (hH : 0 ≤ H) (hB : H ^ 2 ≤ B)
    (j : ℕ) : H ^ exponent j ≤ majorant C B j := by
  induction j with
  | zero => exact hB
  | succ j ih =>
    rw [exponent_succ, pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg hH _) ih 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (loss_ge_one hC _))

/-- The exponential time comparison obtained after removing the truncation
implies the uniform dyadic moment bounds. T can include both time and
regularization parameters. The assumption uses any bound L on the lower
moment, so there is no a priori boundedness requirement for higher moments. -/
theorem majorant_comparison {T : Type*} {m : ℕ → T → ℝ} {τ : T → ℝ}
    {C B D V H : ℝ}
    (hC : 1 ≤ C) (hB : 1 ≤ B) (hD : 0 ≤ D) (hD' : 2 * D ≤ C)
    (hV : V ≤ C) (hH : 0 ≤ H) (hinit : H ^ 2 ≤ B) (hτ : ∀ t, 0 ≤ τ t)
    (hbase : ∀ t, m 0 t ≤ B)
    (comp : ∀ j L, 1 ≤ L → (∀ t, m j t ≤ L) → ∀ t,
      m (j + 1) t ≤ Real.exp (-τ t) * (V * H ^ exponent (j + 1)) +
        (1 - Real.exp (-τ t)) * (D * (exponent (j + 1) : ℝ) ^ 8 * (1 + L ^ 2)))
    (j : ℕ) (t : T) : m j t ≤ majorant C B j := by
  induction j generalizing t with
  | zero => exact hbase t
  | succ j ih =>
    have hL := majorant_ge_one hC hB j
    have hp : (1 : ℝ) ≤ exponent (j + 1) := by exact_mod_cast exponent_pos (j + 1)
    have h₁ : V * H ^ exponent (j + 1) ≤ majorant C B (j + 1) := by
      have hV' : V ≤ C * (exponent (j + 1) : ℝ) ^ 8 :=
        hV.trans (le_mul_of_one_le_right (zero_le_one.trans hC) (one_le_pow₀ hp))
      have hH' : H ^ exponent (j + 1) ≤ majorant C B j ^ 2 := by
        rw [exponent_succ, pow_mul]
        exact pow_le_pow_left₀ (pow_nonneg hH _) (majorant_initial hC hH hinit j) 2
      exact mul_le_mul hV' hH' (pow_nonneg hH _) (zero_le_one.trans (loss_ge_one hC _))
    have h₂ : D * (exponent (j + 1) : ℝ) ^ 8 * (1 + majorant C B j ^ 2) ≤
        majorant C B (j + 1) := by
      calc
        _ ≤ D * (exponent (j + 1) : ℝ) ^ 8 * (2 * majorant C B j ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith [one_le_pow₀ (n := 2) hL]) (by positivity)
        _ = 2 * D * (exponent (j + 1) : ℝ) ^ 8 * majorant C B j ^ 2 := by ring
        _ ≤ _ := by rw [majorant]; gcongr
    have ht : 0 ≤ 1 - Real.exp (-τ t) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hτ t)))
    refine (comp j _ hL ih t).trans ?_
    exact (add_le_add (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_left h₂ ht)).trans (by apply le_of_eq; ring)

section Measure

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- At every fixed threshold strictly above K, the superlevel measure is
bounded by a sequence with limit zero. -/
theorem superlevel_null {w : X → ℝ} {K b : ℝ}
    (hK : 0 ≤ K) (hb : K < b) (hw : ∀ x, 0 ≤ w x)
    (hint : ∀ j, Integrable (fun x => w x ^ exponent j) μ)
    (hbound : ∀ j, (∫ x, w x ^ exponent j ∂μ) ≤ K ^ exponent j) :
    μ {x | b ≤ w x} = 0 := by
  have hb₀ : 0 < b := hK.trans_lt hb
  have hlim : Tendsto (fun j => (K / b) ^ exponent j) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hK hb₀.le)
      ((div_lt_one hb₀).mpr hb)).comp exponent_tendsto
  apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
  refine le_antisymm (ge_of_tendsto' hlim ?_) measureReal_nonneg
  intro j
  rw [div_pow, le_div_iff₀ (pow_pos hb₀ _), mul_comm]
  have sub : {x | b ≤ w x} ⊆ {x | b ^ exponent j ≤ w x ^ exponent j} :=
    fun _ hx => pow_le_pow_left₀ hb₀.le hx _
  calc
    _ ≤ b ^ exponent j * μ.real {x | b ^ exponent j ≤ w x ^ exponent j} :=
      mul_le_mul_of_nonneg_left (measureReal_mono sub) (pow_nonneg hb₀.le _)
    _ ≤ ∫ x, w x ^ exponent j ∂μ :=
      mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun x => pow_nonneg (hw x) _) (hint j) _
    _ ≤ K ^ exponent j := hbound j

/-- Countable rational thresholds turn the dyadic moment bounds into an
almost everywhere bound, including the case K = 0. -/
theorem ae_le_of_dyadic_moments {w : X → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hw : ∀ x, 0 ≤ w x)
    (hint : ∀ j, Integrable (fun x => w x ^ exponent j) μ)
    (hbound : ∀ j, (∫ x, w x ^ exponent j ∂μ) ≤ K ^ exponent j) :
    ∀ᵐ x ∂μ, w x ≤ K := by
  have hq : ∀ᵐ x ∂μ, ∀ q : ℚ, K < (q : ℝ) → w x < q := by
    apply ae_all_iff.mpr
    intro q
    by_cases h : K < (q : ℝ)
    · have hlt : ∀ᵐ x ∂μ, w x < (q : ℝ) := by
        rw [ae_iff]
        simpa only [not_lt] using superlevel_null hK h hw hint hbound
      exact hlt.mono (fun _ hx _ => hx)
    · exact Eventually.of_forall fun _ h' => (h h').elim
  exact hq.mono fun x hx => by
    by_contra! h
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn h
    exact (hx q hq₁).not_ge hq₂.le

/-- The iteration in Section 4, for an arbitrary index set of times and
regularizations.  Each time slice has the *same* essential bound. -/
theorem density_bound {T : Type*} {n : T → X → ℝ} {k C : ℝ} {A : ℕ → ℝ}
    (hC : 1 ≤ C) (hA : ∀ j, 0 ≤ A j)
    (step : ∀ j, A (j + 1) ≤ C * (exponent (j + 1) : ℝ) ^ 8 * A j ^ 2)
    (hint : ∀ t j, Integrable (fun x => max (n t x - k) 0 ^ exponent j) μ)
    (hmoment : ∀ t j, (∫ x, max (n t x - k) 0 ^ exponent j ∂μ) ≤ A j)
    (t : T) : ∀ᵐ x ∂μ, n t x ≤ k + rootBound C (A 0) := by
  have h : ∀ᵐ x ∂μ, max (n t x - k) 0 ≤ rootBound C (A 0) :=
    ae_le_of_dyadic_moments (w := fun x => max (n t x - k) 0)
      (Real.sqrt_nonneg _) (fun _ => le_max_right _ _) (hint t)
      (fun j => (hmoment t j).trans (dyadic_moment_bound hC hA step j))
  exact h.mono fun x hx => by linarith [(le_max_left (n t x - k) 0).trans hx]

/-- Combined estimate for the actual positive part of n-k. The only analytic
inputs beyond integrability are the time comparison and the uniform L² bound.
C may be chosen as max(1, 2D, μ(Ω)) and B as max(1, H², L² bound squared). -/
theorem density_bound_of_comparison {T : Type*} {n : T → X → ℝ} {τ : T → ℝ}
    {C B D H k : ℝ}
    (hC : 1 ≤ C) (hB : 1 ≤ B) (hD : 0 ≤ D) (hD' : 2 * D ≤ C)
    (hV : μ.real Set.univ ≤ C) (hH : 0 ≤ H) (hinit : H ^ 2 ≤ B) (hτ : ∀ t, 0 ≤ τ t)
    (hint : ∀ t j, Integrable (fun x => max (n t x - k) 0 ^ exponent j) μ)
    (hbase : ∀ t, (∫ x, max (n t x - k) 0 ^ 2 ∂μ) ≤ B)
    (comp : ∀ j L, 1 ≤ L → (∀ t, (∫ x, max (n t x - k) 0 ^ exponent j ∂μ) ≤ L) →
      ∀ t, (∫ x, max (n t x - k) 0 ^ exponent (j + 1) ∂μ) ≤
        Real.exp (-τ t) * (μ.real Set.univ * H ^ exponent (j + 1)) +
        (1 - Real.exp (-τ t)) * (D * (exponent (j + 1) : ℝ) ^ 8 * (1 + L ^ 2)))
    (t : T) : ∀ᵐ x ∂μ, n t x ≤ k + rootBound C B := by
  let m := fun (j : ℕ) (s : T) => ∫ x, max (n s x - k) 0 ^ exponent j ∂μ
  have hm := majorant_comparison (m := m) hC hB hD hD' hV hH hinit hτ hbase comp
  exact density_bound (A := majorant C B) hC
    (fun j => zero_le_one.trans (majorant_ge_one hC hB j))
    (fun _ => le_rfl) hint (fun t j => hm j t) t

end Measure
end MichieKing.Iteration
