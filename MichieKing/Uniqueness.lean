import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Uniqueness estimates for the planar Michie–King evolution

Section 6 of the December manuscript. The PDE input is the scalar comparison
inequality for the Neumann inverse energy, with its time derivative represented
by an integrable function. This file proves the subsequent real-analysis
argument including the global Yudovich step, without assuming the root estimate.

The proof below uses a direct subdivision of the primitive of the majorant.
It therefore needs no pointwise differentiability of the energy or its
fractional powers, including at the zero set.
-/

open Filter MeasureTheory Set
open scoped Interval
noncomputable section

namespace MichieKing.Uniqueness

/-- Primitive of the time coefficient, based at zero. -/
def accum (a : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, a u

/-- The nonnegative energy starts at zero and is the primitive of its
Lebesgue-integrable derivative. These are the time hypotheses supplied by
the inverse-Laplacian energy computation. -/
structure Energy (T : ℝ) (y z : ℝ → ℝ) : Prop where
  integrable : IntervalIntegrable z volume 0 T
  primitive : ∀ t ∈ Icc 0 T, y t = accum z t
  nonneg : ∀ t ∈ Icc 0 T, 0 ≤ y t

variable {T : ℝ} {a z y : ℝ → ℝ}

private theorem accum_continuous (ha : IntervalIntegrable a volume 0 T) :
    ContinuousOn (accum a) (Icc 0 T) :=
  (intervalIntegral.continuousOn_primitive_interval' ha left_mem_uIcc).mono Icc_subset_uIcc

private theorem sub_integrable (ha : IntervalIntegrable a volume 0 T)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    IntervalIntegrable a volume s t := by
  apply ha.mono_set
  rw [uIcc_of_le hst, uIcc_of_le (hs.trans (hst.trans ht))]
  exact Icc_subset_Icc hs ht

private theorem accum_sub (ha : IntervalIntegrable a volume 0 T)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    accum a t - accum a s = ∫ u in s..t, a u := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (sub_integrable ha le_rfl hs (hst.trans ht)) (sub_integrable ha hs hst ht)
  unfold accum
  exact sub_eq_of_eq_add (by rw [add_comm]; exact h.symm)

/-- Iterate a single-step estimate on subintervals of small primitive
increment. The intermediate times are constructed by the intermediate value
theorem. The estimate is valid even if the primitive has flat intervals. -/
private theorem subdivide {A : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hA : ContinuousOn A (Icc 0 T)) (d : ℝ) (hd : 0 < d)
    (B : ℕ → ℝ) (init : ∀ n, y s ≤ B n)
    (step : ∀ (n : ℕ) (u v : ℝ), s ≤ u → u ≤ v → v ≤ T →
      A v - A u ≤ d → y u ≤ B n → y v ≤ B (n + 1))
    (n : ℕ) (t : ℝ) (hst : s ≤ t) (ht : t ≤ T)
    (htime : A t - A s ≤ (n + 1 : ℝ) * d) :
    y t ≤ B (n + 1) := by
  induction n generalizing t with
  | zero =>
    exact step 0 s t le_rfl hst ht (by simpa using htime) (init 0)
  | succ n ih =>
    by_cases h : A t - A s ≤ d
    · exact step (n+1) s t le_rfl hst ht h (init (n+1))
    have hmem : A t - d ∈ Icc (A s) (A t) := ⟨by linarith, by linarith⟩
    obtain ⟨u, hu, he⟩ := intermediate_value_Icc hst
      (hA.mono (Icc_subset_Icc hs ht)) hmem
    apply step (n+1) u t hu.1 hu.2 ht (by linarith)
    apply ih u hu.1 (hu.2.trans ht)
    rw [he]
    push_cast at htime
    linarith

/-- Any zero propagates to the end of the interval when zero propagation
has been proved for small increments of a continuous control function. -/
private theorem propagate {A : ℝ → ℝ} (hA : ContinuousOn A (Icc 0 T))
    (d : ℝ) (hd : 0 < d) (init : y 0 = 0)
    (step : ∀ u v, 0 ≤ u → u ≤ v → v ≤ T →
      A v - A u ≤ d → y u ≤ 0 → y v ≤ 0)
    (t : ℝ) (ht : t ∈ Icc 0 T) : y t ≤ 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((A t - A 0) / d)
  have h := (div_lt_iff₀ hd).mp hn
  exact subdivide (y := y) le_rfl hA d hd (fun _ => 0)
    (fun _ => init.le) (fun _ => step) n t ht.1 ht.2 (by linarith)

/-- On a short interval, apply the integral inequality at a point of
maximum. Above the threshold M the nonlinear term is at most K times
this maximum. -/
private theorem short_step (e : Energy T y z)
    (ha : IntervalIntegrable a volume 0 T)
    (hpos : ∀ᵐ u ∂volume.restrict (Icc 0 T), 0 ≤ a u)
    {s t K M : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hK : 0 ≤ K) (hshort : K * (accum a t - accum a s) ≤ 1 / 2)
    (bound : ∀ B : ℝ, M ≤ B → ∀ᵐ u ∂volume.restrict (Icc 0 T),
      y u ≤ B → z u ≤ K * B * a u) :
    y t ≤ max (2 * y s) M := by
  have yc : ContinuousOn y (Icc 0 T) := (accum_continuous e.integrable).congr e.primitive
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hst)
    (yc.mono (Icc_subset_Icc hs ht))
  refine (hmax (right_mem_Icc.mpr hst)).trans ?_
  rcases le_total (y x) M with h | h
  · exact h.trans (le_max_right _ _)
  have hxT := hx.2.trans ht
  have hxn := e.nonneg x ⟨hs.trans hx.1, hxT⟩
  have hsub : Icc s x ⊆ Icc 0 T := Icc_subset_Icc hs hxT
  have hz : y x - y s ≤ K * y x * (accum a x - accum a s) := by
    rw [e.primitive x ⟨hs.trans hx.1, hxT⟩, e.primitive s ⟨hs, hst.trans ht⟩,
      accum_sub e.integrable hs hx.1 hxT, accum_sub ha hs hx.1 hxT,
      ← intervalIntegral.integral_const_mul, ← e.primitive x ⟨hs.trans hx.1, hxT⟩]
    refine intervalIntegral.integral_mono_ae_restrict hx.1
      (sub_integrable e.integrable hs hx.1 hxT)
      ((sub_integrable ha hs hx.1 hxT).const_mul _) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (bound (y x) h),
      ae_restrict_mem measurableSet_Icc] with u hu hum
    exact hu (hmax ⟨hum.1, hum.2.trans hx.2⟩)
  have horder : accum a x ≤ accum a t := by
    apply sub_nonneg.mp
    rw [accum_sub ha (hs.trans hx.1) hx.2 ht]
    exact intervalIntegral.integral_nonneg_of_ae_restrict hx.2
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc (hs.trans hx.1) ht) hpos)
  have hhalf := (mul_le_mul_of_nonneg_left (sub_le_sub horder (le_refl (accum a s))) hK).trans hshort
  have hfinal := mul_le_mul_of_nonneg_left hhalf hxn
  exact le_max_of_le_left (by nlinarith only [hz, hfinal])

/-- The linear comparison principle for absolutely continuous nonnegative
energies. The growth coefficient may be any nonnegative integrable function. -/
theorem gronwall_zero (e : Energy T y z)
    (ha : IntervalIntegrable a volume 0 T)
    (hpos : ∀ᵐ u ∂volume.restrict (Icc 0 T), 0 ≤ a u)
    (hineq : ∀ᵐ u ∂volume.restrict (Icc 0 T), z u ≤ y u * a u) :
    ∀ t ∈ Icc 0 T, y t = 0 := by
  intro t ht
  have h0 := e.primitive 0 ⟨le_rfl, ht.1.trans ht.2⟩
  simp [accum] at h0
  refine le_antisymm (propagate (accum_continuous ha) (1/2) (by norm_num) h0 ?_ t ht)
    (e.nonneg t ht)
  intro s v hs hsv hv hshort hstart
  have h := short_step e ha hpos (K := 1) (M := 0) hs hsv hv zero_le_one
    (by simpa using hshort) (by
      intro B _
      filter_upwards [hineq, hpos] with u hzu hpu
      intro hu
      rw [one_mul]
      exact hzu.trans (mul_le_mul_of_nonneg_right hu hpu))
  exact h.trans (max_le (by linarith) le_rfl)

/-- Once B exceeds the cutoff 4⁻ᑫ, the power in the Yudovich inequality
is bounded by four times B uniformly for 0 ≤ x ≤ B. -/
theorem power_bound {q : ℕ} (hq : 2 ≤ q) {B x : ℝ}
    (hB : (1 / 4 : ℝ)^q ≤ B) (hx : 0 ≤ x) (hxb : x ≤ B) :
    x ^ (1 - 1 / (q : ℝ)) ≤ 4 * B := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := by linarith
  have hb : 0 < B := lt_of_lt_of_le (by positivity) hB
  have he : 0 ≤ 1 - 1 / (q : ℝ) := sub_nonneg.mpr ((div_le_iff₀ hq0).mpr (by linarith))
  have hr : (1/4:ℝ) ≤ B ^ (1 / (q : ℝ)) := by
    have H := Real.rpow_le_rpow (by positivity) hB (show 0 ≤ 1 / (q : ℝ) by positivity)
    rw [← Real.rpow_natCast, one_div (q : ℝ), Real.rpow_rpow_inv (by norm_num) hq0.ne'] at H
    simpa [one_div] using H
  refine (Real.rpow_le_rpow hx hxb he).trans ?_
  rw [Real.rpow_sub hb, Real.rpow_one, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hr hb.le]

/-- The short interval bound, with constants independent of the even
exponent. Here a already contains the constant from the elliptic estimates. -/
theorem yudovich_short (e : Energy T y z)
    (ha : IntervalIntegrable a volume 0 T)
    (hpos : ∀ᵐ u ∂volume.restrict (Icc 0 T), 0 ≤ a u)
    {q : ℕ} (hq : 2 ≤ q)
    (hineq : ∀ᵐ u ∂volume.restrict (Icc 0 T),
      z u ≤ q * a u * y u ^ (1 - 1 / (q : ℝ)))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hshort : accum a t - accum a s ≤ 1 / 8) (hs0 : y s ≤ 0) :
    y t ≤ (1/2:ℝ)^q := by
  have hq0 : 0 < (q : ℝ) := by
    have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  let d : ℝ := 1 / (8 * q)
  let M : ℝ := (1/4:ℝ)^q
  have hM : 0 < M := by unfold M; positivity
  let B : ℕ → ℝ := fun n => 2^n * M
  have step : ∀ (k : ℕ) (u v : ℝ), s ≤ u → u ≤ v → v ≤ T →
      accum a v - accum a u ≤ d → y u ≤ B k → y v ≤ B (k + 1) := by
    intro k u v hu huv hv hsmall hstart
    have hhalf : 4 * (q : ℝ) * (accum a v - accum a u) ≤ 1 / 2 := by
      refine (mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ 4 * (q : ℝ))).trans ?_
      unfold d
      field_simp
      linarith
    have h := short_step e ha hpos (K := 4 * q) (M := M) (hs.trans hu) huv hv
      (by positivity) hhalf (by
        intro b hb
        filter_upwards [hineq, hpos, ae_restrict_mem measurableSet_Icc] with x hx hax hxm
        intro hxb
        have hpow := power_bound hq hb (e.nonneg x hxm) hxb
        have hmul := mul_le_mul_of_nonneg_left hpow
          (show 0 ≤ (q : ℝ) * a x by positivity)
        exact hx.trans (hmul.trans (by apply le_of_eq; ring)))
    refine h.trans (max_le ?_ ?_)
    · unfold B at hstart ⊢
      rw [pow_succ]
      linarith
    · exact le_mul_of_one_le_left hM.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have hn : (↑(q - 1) + 1 : ℝ) = q := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, sub_add_cancel]
  have htime : accum a t - accum a s ≤ ((↑(q - 1) : ℝ) + 1) * d := by
    rw [hn]
    refine hshort.trans ?_
    unfold d
    field_simp
    linarith
  have h := subdivide (y := y) hs (accum_continuous ha) d (by unfold d; positivity)
    B (fun n => hs0.trans (by unfold B; positivity)) step (q - 1) t hst ht htime
  unfold B M at h
  rw [Nat.sub_add_cancel (by omega : 1 ≤ q), ← mul_pow] at h
  norm_num at h
  exact h

/-- Yudovich uniqueness on the entire finite time interval from the
family of differential inequalities for all positive even exponents. -/
theorem yudovich_zero (e : Energy T y z)
    (ha : IntervalIntegrable a volume 0 T)
    (hpos : ∀ᵐ u ∂volume.restrict (Icc 0 T), 0 ≤ a u)
    (hineq : ∀ q : ℕ, 2 ≤ q → Even q →
      ∀ᵐ u ∂volume.restrict (Icc 0 T), z u ≤ q * a u * y u ^ (1 - 1 / (q : ℝ))) :
    ∀ t ∈ Icc 0 T, y t = 0 := by
  intro t ht
  have h0 := e.primitive 0 ⟨le_rfl, ht.1.trans ht.2⟩
  simp [accum] at h0
  refine le_antisymm (propagate (accum_continuous ha) (1/8) (by norm_num) h0 ?_ t ht)
    (e.nonneg t ht)
  intro s v hs hsv hv hshort hstart
  by_contra! hposv
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hposv (by norm_num : (1/2:ℝ) < 1)
  let q := (m+1)+(m+1)
  have hq : 2 ≤ q := by unfold q; omega
  have hev : Even q := ⟨m+1, rfl⟩
  have hb := yudovich_short e ha hpos hq (hineq q hq hev) hs hsv hv hshort hstart
  have hpow : (1/2:ℝ)^q ≤ (1/2:ℝ)^m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold q; omega)
  exact (not_lt.mpr (hb.trans hpow)) hm

/-- Absorption of the first drift integral in (6.1), in terms of its
squared estimate. d is the monotone diffusion pairing, u the first drift
integral, v the second one, and y the Neumann inverse energy. -/
theorem drift_absorption {d u v Y Z C H : ℝ}
    (hd : 0 ≤ d) (hY : 0 ≤ Y) (hC : 0 ≤ C)
    (hbalance : Z / 2 + d = u + v) (hu : u^2 ≤ d * (C * Y)) (hv : v ≤ H * Y) :
    Z ≤ Y * (C + 2 * H) := by
  have hyoung : 2 * u ≤ d + C * Y := by
    by_contra! h
    have hp : 0 ≤ d + C * Y := by positivity
    have hsq := pow_lt_pow_left₀ h hp (by decide : (2:ℕ) ≠ 0)
    nlinarith only [hsq, hu, sq_nonneg (d - C * Y)]
  linarith

/-- For N = r, the scalar balance and the two drift estimates give
vanishing of the inverse energy and hence uniqueness in the PDE reduction. -/
theorem mobility_zero (e : Energy T y z)
    {C H : ℝ} (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hpair : ∀ᵐ u ∂volume.restrict (Icc 0 T), ∃ d i j : ℝ,
      0 ≤ d ∧ z u / 2 + d = i + j ∧ i^2 ≤ d * (C * y u) ∧ j ≤ H * y u) :
    ∀ t ∈ Icc 0 T, y t = 0 := by
  apply gronwall_zero (a := fun _ => C + 2 * H) e intervalIntegrable_const
  · exact Eventually.of_forall (fun _ => by positivity)
  · filter_upwards [hpair, ae_restrict_mem measurableSet_Icc] with u hu hum
    obtain ⟨d, i, j, hd, heq, hi, hj⟩ := hu
    exact drift_absorption hd (e.nonneg u hum) hC heq hi hj

/-- For L j = ‖f‖_{2j} and H = ‖f‖_{H¹}, the recurrence from the
planar W¹,¹ inequality gives the required linear dependence on j. -/
theorem sobolev_iteration {L : ℕ → ℝ} {C H : ℝ} (hC : 1 ≤ C) (hH : 0 ≤ H)
    (hL : ∀ j, 0 ≤ L j) (hbase : L 1 ≤ H)
    (hstep : ∀ j : ℕ, 1 ≤ j →
      L (j+1)^(j+1) ≤ C * (j+1 : ℝ) * (L j)^j * H) :
    ∀ j : ℕ, 1 ≤ j → L j ≤ C * j * H := by
  intro j hj
  have hc : 0 ≤ C := zero_le_one.trans hC
  induction j, hj using Nat.le_induction with
  | base =>
    rw [Nat.cast_one, mul_one]
    exact hbase.trans (le_mul_of_one_le_left hH hC)
  | succ j hj ih =>
    rw [Nat.cast_succ]
    apply (pow_le_pow_iff_left₀ (hL (j+1)) (by positivity) (Nat.succ_ne_zero j)).mp
    have hu := ih.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hc) hH)
    refine (hstep j hj).trans ?_
    have hp := pow_le_pow_left₀ (hL j) hu j
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ C * (j+1:ℝ))) hH).trans ?_
    rw [pow_succ]
    exact le_of_eq (by ring)

/-- Scalar consequence of the second integration by parts in (6.2).
The term B is the boundary contribution and the two terms V and G
represent the bounded interior Laplacian and the other drift term. -/
theorem hessian_comparison {A Y U Z D H V B G q p : ℝ}
    (hA : 1 ≤ A) (hY : 1 ≤ Y) (hu : 0 ≤ U) (huY : U ≤ Y)
    (hq : 2 ≤ q) (hp : 1 ≤ p) (hD : 0 ≤ D)
    (hbalance : Z / 2 + D = H + V + B + G)
    (hH : H ≤ q * p * A ^ (2 / q) * U ^ (1 - 1 / q))
    (hV : V ≤ A * U) (hB : B ≤ 0) (hG : G ≤ A * U) :
    Z ≤ q * (2 * (A + 2*A*Y) * p) * U ^ (1 - 1 / q) := by
  have hq0 : 0 < q := by linarith
  have ha0 : 0 ≤ A := zero_le_one.trans hA
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have he : 1 / q ≤ 1 := (div_le_iff₀ hq0).mpr (by linarith)
  have he' : 2 / q ≤ 1 := (div_le_iff₀ hq0).mpr (by linarith)
  have hr := Real.rpow_nonneg hu (1 - 1 / q)
  have hroot : U ^ (1 / q) ≤ Y :=
    (Real.rpow_le_rpow hu huY (by positivity : 0 ≤ 1 / q)).trans
      (Real.rpow_le_self_of_one_le hY he)
  have hbound : U ≤ U ^ (1 - 1 / q) * Y := by
    have h := mul_le_mul_of_nonneg_left hroot hr
    rw [← Real.rpow_add_of_nonneg hu (sub_nonneg.mpr he) (by positivity : 0 ≤ 1 / q),
      sub_add_cancel, Real.rpow_one] at h
    exact h
  have hfirst := hH.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hA he')
      (show 0 ≤ q * p by positivity)) hr)
  have hqp : 1 ≤ q * p := one_le_mul_of_one_le_of_one_le (by linarith) hp
  have hsecond := mul_le_mul_of_nonneg_left
    (hbound.trans (le_mul_of_one_le_left
      (mul_nonneg hr (zero_le_one.trans hY)) hqp)) ha0
  linarith only [hbalance, hD, hfirst, hsecond, hV, hB, hG]

/-- For N = 1, (6.1), (6.2) and the Sobolev/Hölder estimates imply
uniqueness at the level of the Neumann inverse energy. Here a absorbs
the constant in the Hessian estimate and the H¹ norm of the density. -/
theorem constant_zero (e : Energy T y z)
    (ha : IntervalIntegrable a volume 0 T)
    (hpos : ∀ᵐ u ∂volume.restrict (Icc 0 T), 1 ≤ a u)
    {A Y : ℝ} (hA : 1 ≤ A) (hY : 1 ≤ Y) (hy : ∀ t ∈ Icc 0 T, y t ≤ Y)
    (hpair : ∀ q : ℕ, 2 ≤ q → Even q →
      ∀ᵐ u ∂volume.restrict (Icc 0 T), ∃ D H V B G : ℝ,
      0 ≤ D ∧ z u / 2 + D = H + V + B + G ∧
      H ≤ q * a u * A ^ (2 / (q:ℝ)) * y u ^ (1 - 1 / (q:ℝ)) ∧
      V ≤ A * y u ∧ B ≤ 0 ∧ G ≤ A * y u) :
    ∀ t ∈ Icc 0 T, y t = 0 := by
  apply yudovich_zero e (ha.const_mul (2 * (A + 2*A*Y)))
  · filter_upwards [hpos] with u hu
    have h1 := zero_le_one.trans hA
    have h2 := zero_le_one.trans hY
    have h3 := zero_le_one.trans hu
    positivity
  intro q hq hev
  filter_upwards [hpair q hq hev, hpos, ae_restrict_mem measurableSet_Icc] with u h hu hum
  obtain ⟨D, H, V, B, G, hD, heq, hh, hv, hb, hg⟩ := h
  exact hessian_comparison hA hY (e.nonneg u hum) (hy u hum)
    (by exact_mod_cast hq : (2:ℝ) ≤ q) hu hD heq hh hv hb hg

end MichieKing.Uniqueness
