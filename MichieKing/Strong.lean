import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith

/-!
# Strong convergence from the two entropy identities

Abstract real inner-product-space arguments from Section 7 of the paper.
The time at which the energy is evaluated may vary along the sequence.
The spaces model densities, potential gradients and space-time vector fields.
Weak convergence, the energy balances, and the supporting inequality for the
entropy must be supplied by the PDE theory. No compactness or differentiability
of a PDE solution is asserted here.
-/

open Filter Topology
open scoped InnerProductSpace

namespace MichieKing.Strong

variable {E P Z : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup P]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Weak convergence against every fixed vector. In a real Hilbert space these
are precisely the tests by continuous linear functionals. -/
def WeakTo (f : ℕ → E) (x : E) : Prop :=
  ∀ y : E, Tendsto (fun j => ⟪f j, y⟫_ℝ) atTop (𝓝 ⟪x, y⟫_ℝ)

/-- Cauchy--Schwarz controls a varying test vector. This is used for both
the moving dissipation cutoff and the second entropy cross term. -/
theorem weak_strong_pair {f g : ℕ → E} {x y : E} {C : ℝ}
    (hf : WeakTo f x) (hb : ∀ j, ‖f j‖ ≤ C) (hg : Tendsto g atTop (𝓝 y)) :
    Tendsto (fun j => ⟪f j, g j⟫_ℝ) atTop (𝓝 ⟪x, y⟫_ℝ) := by
  have hdiff : Tendsto (fun j => ⟪f j, g j - y⟫_ℝ) atTop (𝓝 0) := by
    have hz : Tendsto (fun j => C * ‖g j - y‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hg).const_mul C
    refine squeeze_zero_norm (fun j => ?_) hz
    refine (norm_inner_le_norm (f j) (g j - y)).trans ?_
    exact mul_le_mul_of_nonneg_right (hb j) (norm_nonneg _)
  simpa only [inner_sub_right, sub_add_cancel, zero_add] using hdiff.add (hf y)

/-- For a varying time cutoff, pass the cutoff to the test vector.
In the intended application `cut` multiplies by the indicator of the time
interval, `z` is the target field extended by zero, and `hoverlap` expresses
agreement of the weak limit with that field where the density is positive.
No identification of the weak limit on vacuum is assumed. -/
theorem moving_dissipation_test {X : ℕ → Z} {Xlim z : Z} {C : ℝ}
    (cut : ℕ → Z → Z)
    (hself : ∀ j x y, ⟪cut j x, y⟫_ℝ = ⟪x, cut j y⟫_ℝ)
    (hcut : Tendsto (fun j => cut j z) atTop (𝓝 z))
    (hweak : WeakTo X Xlim) (hb : ∀ j, ‖X j‖ ≤ C)
    (hoverlap : ⟪Xlim - z, z⟫_ℝ = 0) :
    Tendsto (fun j => ⟪cut j (X j), z⟫_ℝ) atTop (𝓝 (‖z‖ ^ 2)) := by
  rw [inner_sub_left, sub_eq_zero, real_inner_self_eq_norm_sq] at hoverlap
  simp only [hself]
  rw [← hoverlap]
  exact weak_strong_pair hweak hb hcut

omit [InnerProductSpace ℝ E] in
/-- Recover norm convergence from a quadratic error budget. -/
theorem norm_limit_of_sq_bound {u : ℕ → E} {x : E} {b : ℕ → ℝ} {a : ℝ}
    (ha : 0 < a) (hle : ∀ j, a * ‖u j - x‖ ^ 2 ≤ b j)
    (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 x) := by
  have hb' : Tendsto (fun j => b j / a) atTop (𝓝 0) := by
    simpa only [zero_div] using hb.div_const a
  have hs : Tendsto (fun j => ‖u j - x‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => sq_nonneg _) (fun j => ?_) hb'
    rw [le_div_iff₀ ha, mul_comm]
    exact hle j
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

/-- The entropy tangent controls the distance to the weak limit. Applied
also at large times in Section 8, after convergence of the interaction. -/
theorem strong_of_entropy {n : ℕ → E} {u a : E} {F : E → ℝ} {c : ℝ}
    (hc : 0 < c) (hw : WeakTo n u)
    (hconv : ∀ j, c * ‖n j - u‖ ^ 2 ≤ F (n j) - F u - ⟪n j - u, a⟫_ℝ)
    (he : Tendsto (fun j => F (n j)) atTop (𝓝 (F u))) :
    Tendsto n atTop (𝓝 u) := by
  apply norm_limit_of_sq_bound hc hconv
  simp only [inner_sub_left]
  simpa only [sub_self] using (he.sub_const (F u)).sub ((hw a).sub_const ⟪u, a⟫_ℝ)

/-- At a moving time, the free energy forces all nonnegative defects to
vanish. Here `n` is the density, `v` the potential gradient, and `G` the
gradient of the Dirichlet inverse. The fields `X` have already been cut off
at the corresponding times. The numbers `R j` measure the parabolic
dissipation. An inequality suffices for the approximants since their
regularized entropy dominates `F`. The limit must satisfy equality.

The pairing condition can be obtained from `moving_dissipation_test`.
Expanding the squared distance to `z` avoids a separate liminf argument. -/
theorem energy_strong
    {n : ℕ → E} {u a : E} {v : ℕ → P} {X : ℕ → Z} {z : Z}
    {F : E → ℝ} {G : E → P} {c : ℝ}
    {I R start : ℕ → ℝ} {Ilim initial : ℝ}
    (hc : 0 < c) (hw : WeakTo n u)
    (hconv : ∀ j, c * ‖n j - u‖ ^ 2 ≤ F (n j) - F u - ⟪n j - u, a⟫_ℝ)
    (hG : Tendsto (fun j => G (n j)) atTop (𝓝 (G u)))
    (hI : Tendsto I atTop (𝓝 Ilim)) (hstart : Tendsto start atTop (𝓝 initial))
    (hR : ∀ j, 0 ≤ R j)
    (hpair : Tendsto (fun j => ⟪X j, z⟫_ℝ) atTop (𝓝 (‖z‖ ^ 2)))
    (happ : ∀ j, F (n j) - I j / 2 + ‖v j - G (n j)‖ ^ 2 / 2 +
      ‖X j‖ ^ 2 + R j ≤ start j)
    (hlim : F u - Ilim / 2 + ‖z‖ ^ 2 = initial) :
    Tendsto n atTop (𝓝 u) ∧ Tendsto v atTop (𝓝 (G u)) ∧
    Tendsto X atTop (𝓝 z) ∧ Tendsto R atTop (𝓝 0) ∧
    Tendsto (fun j => F (n j)) atTop (𝓝 (F u)) := by
  let B : ℕ → ℝ := fun j =>
    start j + I j / 2 - 2 * ⟪X j, z⟫_ℝ + ‖z‖ ^ 2
  have hB : Tendsto B atTop (𝓝 (F u)) := by
    have h := ((hstart.add (hI.div_const 2)).sub (hpair.const_mul 2)).add_const (‖z‖ ^ 2)
    have he : initial + Ilim / 2 - 2 * ‖z‖ ^ 2 + ‖z‖ ^ 2 = F u := by linarith
    rw [he] at h
    exact h
  have hbalance (j : ℕ) :
      F (n j) + ‖v j - G (n j)‖ ^ 2 / 2 + ‖X j - z‖ ^ 2 + R j ≤ B j := by
    dsimp [B]
    rw [norm_sub_sq_real (X j) z]
    linarith only [happ j]
  have hlow (j : ℕ) : F u + ⟪n j - u, a⟫_ℝ ≤ F (n j) := by
    linarith only [hconv j, mul_nonneg hc.le (sq_nonneg ‖n j - u‖)]
  have hupp (j : ℕ) : F (n j) ≤ B j := by
    linarith only [hbalance j, sq_nonneg ‖v j - G (n j)‖, sq_nonneg ‖X j - z‖, hR j]
  have hl : Tendsto (fun j => F u + ⟪n j - u, a⟫_ℝ) atTop (𝓝 (F u)) := by
    simp only [inner_sub_left]
    simpa only [sub_self, add_zero] using ((hw a).sub_const ⟪u, a⟫_ℝ).const_add (F u)
  have he : Tendsto (fun j => F (n j)) atTop (𝓝 (F u)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hl hB hlow hupp
  have hgap : Tendsto (fun j => B j - F (n j)) atTop (𝓝 0) := by
    simpa only [sub_self] using hB.sub he
  refine ⟨strong_of_entropy hc hw hconv he, ?_, ?_, ?_, he⟩
  · have hv : Tendsto (fun j => v j - G (n j)) atTop (𝓝 0) := by
      refine norm_limit_of_sq_bound (a := 1/2) (by norm_num) (fun j => ?_) hgap
      simp only [sub_zero]
      linarith only [hbalance j, sq_nonneg ‖X j - z‖, hR j]
    simpa only [sub_add_cancel, zero_add] using hv.add hG
  · refine norm_limit_of_sq_bound (a := 1) zero_lt_one (fun j => ?_) hgap
    linarith only [hbalance j, sq_nonneg ‖v j - G (n j)‖, hR j]
  · refine squeeze_zero hR (fun j => ?_) hgap
    linarith only [hbalance j, sq_nonneg ‖v j - G (n j)‖, sq_nonneg ‖X j - z‖]

/-- The second entropy gives strong convergence of the unweighted
gradients. The variable `g` models the density gradients, `b` the drifts
with the ratio coefficient, and `L₀`, `L₁` the endpoint integrals. -/
theorem gradient_strong
    {g b : ℕ → Z} {g₀ b₀ : Z} {C : ℝ}
    {L₀ L₁ : ℕ → ℝ} {l₀ l₁ : ℝ}
    (hw : WeakTo g g₀) (hbound : ∀ j, ‖g j‖ ≤ C)
    (hb : Tendsto b atTop (𝓝 b₀))
    (h₀ : Tendsto L₀ atTop (𝓝 l₀)) (h₁ : Tendsto L₁ atTop (𝓝 l₁))
    (happ : ∀ j, L₁ j + ‖g j‖ ^ 2 = L₀ j + ⟪g j, b j⟫_ℝ)
    (hlim : l₁ + ‖g₀‖ ^ 2 = l₀ + ⟪g₀, b₀⟫_ℝ) :
    Tendsto g atTop (𝓝 g₀) := by
  have hp := weak_strong_pair hw hbound hb
  have hs := (((h₀.add hp).sub h₁).sub ((hw g₀).const_mul 2)).add_const (‖g₀‖ ^ 2)
  have he : l₀ + ⟪g₀, b₀⟫_ℝ - l₁ - 2 * ⟪g₀, g₀⟫_ℝ + ‖g₀‖ ^ 2 = 0 := by
    rw [real_inner_self_eq_norm_sq]
    linarith
  rw [he] at hs
  refine norm_limit_of_sq_bound (a := 1) zero_lt_one (fun j => ?_) hs
  rw [norm_sub_sq_real]
  linarith only [happ j]

/-- Compactness of the time interval turns convergence along moving times
into uniform convergence. The limit is required to be continuous. -/
theorem uniform_of_moving_times {T Y : Type*} [TopologicalSpace T] [SeqCompactSpace T]
    [PseudoMetricSpace Y] {f : T → Y} {F : ℕ → T → Y}
    (hf : Continuous f)
    (hm : ∀ (k : ℕ → ℕ) (s : ℕ → T) (t : T), Tendsto k atTop atTop →
      Tendsto s atTop (𝓝 t) → Tendsto (fun j => F (k j) (s j)) atTop (𝓝 (f t))) :
    TendstoUniformly F f atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  rw [eventually_atTop]
  by_contra! h
  have hex : ∀ j : ℕ, ∃ p : ℕ × T, j ≤ p.1 ∧ ε ≤ dist (f p.2) (F p.1 p.2) := by
    intro j
    obtain ⟨k, hk, t, ht⟩ := h j
    exact ⟨(k, t), hk, ht⟩
  choose p hp using hex
  obtain ⟨t, φ, hφ, ht⟩ := SeqCompactSpace.tendsto_subseq (fun j => (p j).2)
  have hk : Tendsto (fun j => (p j).1) atTop atTop :=
    tendsto_atTop_mono (fun j => (hp j).1) tendsto_id
  have hF := hm _ _ _ (hk.comp hφ.tendsto_atTop) ht
  have hd := ((hf.tendsto t).comp ht).dist hF
  rw [dist_self] at hd
  obtain ⟨j, hj⟩ := (hd.eventually (gt_mem_nhds hε)).exists
  exact not_lt_of_ge (hp (φ j)).2 hj

section Integration

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A continuous entropy is integrable on a bounded density range
over a finite measure space. Only continuity on the range is needed. -/
theorem integrable_on_density_range [IsFiniteMeasure μ] {x : Lp ℝ 2 μ}
    {K : ℝ} {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc 0 K))
    (hx : ∀ᵐ q ∂μ, x q ∈ Set.Icc 0 K) :
    Integrable (fun q => F (x q)) μ := by
  classical
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  have hm := hF.measurable_piecewise (continuousOn_const (c := (0 : ℝ))) measurableSet_Icc
  have hcomp := (hm.comp_aemeasurable (Lp.aestronglyMeasurable x).aemeasurable).aestronglyMeasurable
  refine Integrable.of_bound (hcomp.congr ?_) C ?_
  · filter_upwards [hx] with q hq
    exact Set.piecewise_eq_of_mem _ _ _ hq
  · exact hx.mono (fun q hq => hC (x q) hq)

/-- The pointwise quadratic support inequality for the entropy lifts
to a Hilbert-space inequality for square-integrable densities. -/
theorem integral_support {F : ℝ → ℝ} {x y a : Lp ℝ 2 μ} {c : ℝ}
    (hy : Integrable (fun q => F (y q)) μ)
    (hx : Integrable (fun q => F (x q)) μ)
    (hpt : ∀ᵐ q ∂μ, c * (y q - x q) ^ 2 ≤ F (y q) - F (x q) - a q * (y q - x q)) :
    c * ‖y - x‖ ^ 2 ≤
      (∫ q, F (y q) ∂μ) - (∫ q, F (x q) ∂μ) - ⟪y - x, a⟫_ℝ := by
  have hi := L2.integrable_inner (𝕜 := ℝ) (y - x) a
  have hj := L2.integrable_inner (𝕜 := ℝ) (y - x) (y - x)
  have hdiff : Integrable (fun q => F (y q) - F (x q)) μ := hy.sub hx
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def,
    ← integral_const_mul, ← integral_sub hy hx, ← integral_sub hdiff hi]
  apply integral_mono_ae (hj.const_mul c) ((hy.sub hx).sub hi)
  filter_upwards [hpt, Lp.coeFn_sub y x] with q hq hd
  change (y - x) q = y q - x q at hd
  change c * ((y - x) q * (y - x) q) ≤ F (y q) - F (x q) - a q * (y - x) q
  rw [hd, ← sq]
  exact hq

/-- Multiplication of a square-integrable field by a measurable time cutoff.
Using strict inequality chooses a representative without the terminal slice. -/
noncomputable def timeCut {clock : Ω → ℝ} (hm : Measurable clock) (t : ℝ)
    (x : Lp Z 2 μ) : Lp Z 2 μ :=
  MemLp.toLp _ ((Lp.memLp x).indicator (measurableSet_lt hm (measurable_const (a := t))))

omit [InnerProductSpace ℝ Z] in
theorem timeCut_apply {clock : Ω → ℝ} (hm : Measurable clock) (t : ℝ) (x : Lp Z 2 μ) :
    ∀ᵐ q ∂μ, timeCut hm t x q = {p | clock p < t}.indicator x q :=
  MemLp.coeFn_toLp _

theorem timeCut_self_adjoint {clock : Ω → ℝ} (hm : Measurable clock) (t : ℝ)
    (x y : Lp Z 2 μ) :
    ⟪timeCut hm t x, y⟫_ℝ = ⟪x, timeCut hm t y⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [timeCut_apply hm t x, timeCut_apply hm t y] with q hx hy
  rw [hx, hy]
  by_cases h : clock q < t <;> simp [Set.indicator, h]

/-- On vectors already supported before the limiting time, moving time
cutoffs converge in the actual space-time L² norm. -/
theorem timeCut_tendsto {clock : Ω → ℝ} (hm : Measurable clock) {t : ℝ} {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 t)) (z : Lp Z 2 μ)
    (hz : ∀ᵐ q ∂μ, t ≤ clock q → z q = 0) :
    Tendsto (fun j => timeCut hm (s j) z) atTop (𝓝 z) := by
  let d : ℕ → Lp Z 2 μ := fun j => timeCut hm (s j) z - z
  have hd (j : ℕ) : ∀ᵐ q ∂μ, d j q = {p | clock p < s j}.indicator z q - z q := by
    filter_upwards [Lp.coeFn_sub (timeCut hm (s j) z) z, timeCut_apply hm (s j) z] with q h₁ h₂
    exact h₁.trans (congrArg (fun y => y - z q) h₂)
  have he : Tendsto (fun j => ∫ q, ⟪d j q, d j q⟫_ℝ ∂μ) atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun q => ⟪z q, z q⟫_ℝ)
      (fun j => (L2.integrable_inner (𝕜 := ℝ) (d j) (d j)).aestronglyMeasurable)
      (L2.integrable_inner z z) ?_ ?_
    · intro j
      filter_upwards [hd j] with q hq
      rw [hq]
      by_cases h : clock q < s j <;>
        simp [Set.indicator, h, real_inner_self_eq_norm_sq]
    · filter_upwards [hz, ae_all_iff.mpr hd] with q hq hdiff
      apply tendsto_const_nhds.congr'
      rcases lt_or_ge (clock q) t with h | h
      · filter_upwards [hs.eventually (lt_mem_nhds h)] with j hj
        simp [hdiff j, Set.indicator, hj]
      · filter_upwards with j
        simp [hdiff j, Set.indicator, hq h]
  rw [integral_zero] at he
  change Tendsto (fun j => ⟪d j, d j⟫_ℝ) atTop (𝓝 0) at he
  simp only [real_inner_self_eq_norm_sq] at he
  refine norm_limit_of_sq_bound (a := 1) zero_lt_one (fun j => ?_) he
  simp [d]

/-- Only agreement wherever the target is nonzero is required. Hence any
unidentified weak limit on the vacuum set is allowed in the input. -/
theorem timeCut_pair {clock : Ω → ℝ} (hm : Measurable clock) {t : ℝ} {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 t)) {z Xlim : Lp Z 2 μ} {X : ℕ → Lp Z 2 μ} {C : ℝ}
    (hz : ∀ᵐ q ∂μ, t ≤ clock q → z q = 0)
    (hw : WeakTo X Xlim) (hb : ∀ j, ‖X j‖ ≤ C)
    (hag : ∀ᵐ q ∂μ, z q ≠ 0 → Xlim q = z q) :
    Tendsto (fun j => ⟪timeCut hm (s j) (X j), z⟫_ℝ) atTop (𝓝 (‖z‖ ^ 2)) := by
  refine moving_dissipation_test (fun j => timeCut hm (s j))
    (fun j => timeCut_self_adjoint hm (s j)) (timeCut_tendsto hm hs z hz) hw hb ?_
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hag, Lp.coeFn_sub Xlim z] with q hq hsub
  change (Xlim - z) q = Xlim q - z q at hsub
  rw [hsub]
  by_cases h : z q = 0
  · simp [h]
  · simp [hq h]

/-- Uniform convergence of the scalar entropies on the density range and
strong L² convergence of the traces imply convergence of the integrated
endpoint entropies. The proof extracts a.e. convergence along subsubsequences
and uses the dominated convergence theorem on the finite spatial domain. -/
theorem endpoint_entropy [IsFiniteMeasure μ]
    {x : Lp ℝ 2 μ} {n : ℕ → Lp ℝ 2 μ} {K : ℝ} {F : ℝ → ℝ} {Fj : ℕ → ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc 0 K)) (hFj : ∀ j, ContinuousOn (Fj j) (Set.Icc 0 K))
    (hU : TendstoUniformlyOn Fj F atTop (Set.Icc 0 K))
    (hx : ∀ᵐ q ∂μ, x q ∈ Set.Icc 0 K)
    (hn : ∀ j, ∀ᵐ q ∂μ, n j q ∈ Set.Icc 0 K)
    (ht : Tendsto n atTop (𝓝 x)) :
    Tendsto (fun j => ∫ q, Fj j (n j q) ∂μ) atTop (𝓝 (∫ q, F (x q) ∂μ)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  apply tendsto_of_subseq_tendsto
  intro k hk
  obtain ⟨φ, hφ, hpt⟩ := (tendstoInMeasure_of_tendsto_Lp (ht.comp hk)).exists_seq_tendsto_ae
  have hidx := hk.comp hφ.tendsto_atTop
  have hU' : TendstoUniformlyOn (fun j => Fj (k (φ j))) F atTop (Set.Icc 0 K) := by
    exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      hidx.eventually (Metric.tendstoUniformlyOn_iff.mp hU ε hε)
  refine ⟨φ, tendsto_integral_filter_of_dominated_convergence (fun _ => C + 1)
    ?_ ?_ (integrable_const _) ?_⟩
  · exact Eventually.of_forall fun j =>
      (integrable_on_density_range (hFj (k (φ j))) (hn (k (φ j)))).aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU' 1 zero_lt_one] with j hj
    filter_upwards [hn (k (φ j))] with q hq
    have hd := hj _ hq
    rw [dist_comm, dist_eq_norm] at hd
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add hd.le (hC _ hq)).trans (add_comm _ _).le)
  · filter_upwards [hpt, hx, ae_all_iff.mpr hn] with q hq hqx hqn
    exact hU'.tendsto_comp (hF.continuousWithinAt hqx)
      (tendsto_nhdsWithin_iff.mpr ⟨hq, Eventually.of_forall (fun j => hqn (k (φ j)))⟩)

end Integration

end MichieKing.Strong
