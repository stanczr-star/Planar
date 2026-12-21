import MichieKing.Strong
import MichieKing.Entropy
import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Entropy tangents and convergence for the planar Michie--King pressure

Sections 7 and 8 of the manuscript use the same upgrade from weak to strong
density convergence. This file constructs the actual enthalpy in spatial L²
and integrates the supporting parabola for the kinetic entropy. It also
proves weak-to-strong continuity of compact linear maps on bounded sequences
and applies it to the interaction in the paper. Compactness of the Dirichlet
inverse itself and the weak convergence of the density are analytic inputs.
-/

noncomputable section

open Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace MichieKing.Tangent

open Pressure Strong

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {a θ K : ℝ} {x y : Lp ℝ 2 μ} {n : ℕ → Lp ℝ 2 μ}

/-- The internal part of the free energy on the space of densities. -/
def internal (a θ : ℝ) (x : Lp ℝ 2 μ) : ℝ := ∫ q, F a θ (x q) ∂μ

/-- The enthalpy of a bounded density is square integrable even when
the density vanishes on a set of positive measure. -/
theorem enthalpy_memLp (ha : 0 < a) (hθ : 0 < θ)
    (hx : ∀ᵐ q ∂μ, x q ∈ Set.Icc 0 K) :
    MemLp (fun q => θ * U a (x q / θ)) 2 μ := by
  have hc := enthalpy_continuousOn ha hθ K
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact MemLp.of_bound (integrable_on_density_range hc hx).aestronglyMeasurable C
    (hx.mono fun q hq => hC (x q) hq)

/-- The L² representative of the entropy tangent at `x`. -/
def enthalpy (ha : 0 < a) (hθ : 0 < θ)
    (hx : ∀ᵐ q ∂μ, x q ∈ Set.Icc 0 K) : Lp ℝ 2 μ :=
  (enthalpy_memLp ha hθ hx).toLp _

theorem enthalpy_ae (ha : 0 < a) (hθ : 0 < θ)
    (hx : ∀ᵐ q ∂μ, x q ∈ Set.Icc 0 K) :
    ∀ᵐ q ∂μ, enthalpy ha hθ hx q = θ * U a (x q / θ) :=
  MemLp.coeFn_toLp _

/-- Integrated uniform convexity with the explicit curvature of the
classical Michie--King law. Both densities may take the value zero. -/
theorem integral_F_support (ha : 0 < a) (hθ : 0 < θ)
    (hx : ∀ᵐ q ∂μ, x q ∈ Set.Icc 0 K) (hy : ∀ᵐ q ∂μ, y q ∈ Set.Icc 0 K) :
    curvature a θ K * ‖y - x‖ ^ 2 ≤
      internal a θ y - internal a θ x - ⟪y - x, enthalpy ha hθ hx⟫_ℝ := by
  have hc := F_continuousOn ha hθ K
  apply integral_support (integrable_on_density_range hc hy) (integrable_on_density_range hc hx)
  filter_upwards [hx, hy, enthalpy_ae ha hθ hx] with q hqx hqy hq
  rw [hq]
  exact F_support ha hθ hqx hqy

/-- Section 8, the return from good times. When the total energy and the
interaction both converge, bounded weakly convergent densities converge
strongly in L². The interaction is exactly the integral used in Section 2. -/
theorem strong_of_energy_interaction (ha : 0 < a) (hθ : 0 < θ) (hK : 0 < K)
    (hx : ∀ᵐ q ∂μ, x q ∈ Set.Icc 0 K) (hn : ∀ j, ∀ᵐ q ∂μ, n j q ∈ Set.Icc 0 K)
    (hw : WeakTo n x) {v : ℕ → Lp ℝ 2 μ} {u : Lp ℝ 2 μ}
    (hE : Tendsto (fun j => Entropy.energy a θ μ (n j) (v j))
      atTop (𝓝 (Entropy.energy a θ μ x u)))
    (hI : Tendsto (fun j => Entropy.I μ (n j) (v j)) atTop (𝓝 (Entropy.I μ x u))) :
    Tendsto n atTop (𝓝 x) := by
  apply strong_of_entropy (F := internal a θ) (curvature_pos ha hθ hK) hw
    (fun j => integral_F_support ha hθ hx (hn j))
  simpa only [internal, Entropy.energy, sub_add_cancel] using hE.add (hI.div_const 2)

/-- A pointwise bound on a finite measure space controls the L² norms of
the entire sequence. -/
theorem density_norm_bound (hx : ∀ᵐ q ∂μ, x q ∈ Set.Icc 0 K) :
    ‖x‖ ≤ ‖Lp.const 2 μ K‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hx, Lp.coeFn_const 2 μ K] with q hq he
  rw [he, Function.const_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hq.1]
  exact hq.2.trans (le_abs_self K)

/-- Every convergent subsequence of compact images has the image of the weak
limit as its limit. Use the adjoint to identify that limit, independently
of symmetry or a particular differential operator. -/
theorem compact_image_strong {H P : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
    {u : ℕ → H} {f : H} {B : ℝ} (G : H →L[ℝ] P) (hG : IsCompactOperator G)
    (hb : ∀ j, ‖u j‖ ≤ B) (hw : WeakTo u f) :
    Tendsto (fun j => G (u j)) atTop (𝓝 (G f)) := by
  obtain ⟨S, hS, hsub⟩ := hG.image_closedBall_subset_compact B
  apply tendsto_of_subseq_tendsto
  intro k hk
  have him (j : ℕ) : G (u (k j)) ∈ S := by
    refine hsub ⟨u (k j), ?_, rfl⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using hb (k j)
  obtain ⟨y, _, φ, hφ, hlim⟩ := hS.tendsto_subseq him
  have he : y = G f := by
    apply ext_inner_right ℝ
    intro w
    have hu := (hw (G.adjoint w)).comp (hk.comp hφ.tendsto_atTop)
    have htest := hlim.inner (𝕜 := ℝ) (tendsto_const_nhds (x := w))
    simp only [Function.comp_def, ContinuousLinearMap.adjoint_inner_right] at hu htest
    exact tendsto_nhds_unique htest hu
  rw [he] at hlim
  exact ⟨φ, hlim⟩

/-- Weak density convergence and compactness of the potential operator suffice
for convergence of the interaction, with no assumption that products converge. -/
theorem interaction_limit (G : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (hG : IsCompactOperator G)
    (hn : ∀ j, ∀ᵐ q ∂μ, n j q ∈ Set.Icc 0 K) (hw : WeakTo n x) :
    Tendsto (fun j => Entropy.I μ (n j) (G (n j))) atTop (𝓝 (Entropy.I μ x (G x))) := by
  have hb (j : ℕ) := density_norm_bound (hn j)
  have hp := weak_strong_pair hw hb (compact_image_strong G hG hb hw)
  have hI (p q : Lp ℝ 2 μ) : Entropy.I μ p q = ⟪p, q⟫_ℝ := by
    rw [real_inner_comm, L2.inner_def]
    rfl
  simpa only [hI] using hp

/-- The upgrade required at stationary limit points follows from weak
convergence and convergence of the free energy for a compact potential map. -/
theorem strong_of_energy (ha : 0 < a) (hθ : 0 < θ) (hK : 0 < K)
    (G : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (hG : IsCompactOperator G)
    (hx : ∀ᵐ q ∂μ, x q ∈ Set.Icc 0 K) (hn : ∀ j, ∀ᵐ q ∂μ, n j q ∈ Set.Icc 0 K)
    (hw : WeakTo n x)
    (hE : Tendsto (fun j => Entropy.energy a θ μ (n j) (G (n j)))
      atTop (𝓝 (Entropy.energy a θ μ x (G x)))) :
    Tendsto n atTop (𝓝 x) :=
  strong_of_energy_interaction ha hθ hK hx hn hw hE (interaction_limit G hG hn hw)

/-- Section 7 specialized to the physical entropy. The spatial operators
`G` and `B` model the Dirichlet inverse and its gradient. The variable `v`
models the actual parabolic potential gradients. The sequence `X` consists
of the full space-time dissipation fields on a fixed cylinder. The target
`z` is the limiting field restricted to times strictly below `t`.

The input `hag` identifies the weak limit only where `z` is nonzero.
The parabolic energy bound and limiting equality give joint convergence
at the moving times `s j` and rule out any residual dissipation. -/
theorem moving_energy_strong
    {Q P Z : Type*} [MeasurableSpace Q] {ν : Measure Q}
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {clock : Q → ℝ} (hm : Measurable clock) {t : ℝ} {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 t))
    (ha : 0 < a) (hθ : 0 < θ) (hK : 0 < K)
    (G : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (hG : IsCompactOperator G)
    (B : Lp ℝ 2 μ →L[ℝ] P) (hB : IsCompactOperator B)
    (hx : ∀ᵐ q ∂μ, x q ∈ Set.Icc 0 K) (hn : ∀ j, ∀ᵐ q ∂μ, n j q ∈ Set.Icc 0 K)
    (hw : WeakTo n x)
    {v : ℕ → P} {z Xlim : Lp Z 2 ν} {X : ℕ → Lp Z 2 ν} {C : ℝ}
    (hz : ∀ᵐ q ∂ν, t ≤ clock q → z q = 0)
    (hX : WeakTo X Xlim) (hb : ∀ j, ‖X j‖ ≤ C)
    (hag : ∀ᵐ q ∂ν, z q ≠ 0 → Xlim q = z q)
    {R start : ℕ → ℝ} {initial : ℝ}
    (hstart : Tendsto start atTop (𝓝 initial)) (hR : ∀ j, 0 ≤ R j)
    (happ : ∀ j, Entropy.energy a θ μ (n j) (G (n j)) + ‖v j - B (n j)‖ ^ 2 / 2 +
      ‖timeCut hm (s j) (X j)‖ ^ 2 + R j ≤ start j)
    (hlim : Entropy.energy a θ μ x (G x) + ‖z‖ ^ 2 = initial) :
    Tendsto n atTop (𝓝 x) ∧ Tendsto v atTop (𝓝 (B x)) ∧
    Tendsto (fun j => timeCut hm (s j) (X j)) atTop (𝓝 z) ∧
    Tendsto R atTop (𝓝 0) ∧
    Tendsto (fun j => internal a θ (n j)) atTop (𝓝 (internal a θ x)) := by
  exact energy_strong (F := internal a θ) (G := B)
    (X := fun j => timeCut hm (s j) (X j)) (v := v)
    (curvature_pos ha hθ hK) hw (fun j => integral_F_support ha hθ hx (hn j))
    (compact_image_strong B hB (fun j => density_norm_bound (hn j)) hw)
    (interaction_limit G hG hn hw) hstart hR (timeCut_pair hm hs hz hX hb hag) happ hlim

end MichieKing.Tangent

end
