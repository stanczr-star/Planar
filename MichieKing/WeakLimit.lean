import MichieKing.Coefficients
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Weak limit of the diffusion and drift terms (Section 5.1)

Use a measure space for the space-time cylinder and a real inner product
space for the gradient values.  The approximation and compactness hypotheses
are explicit.  The coefficient multipliers act on genuine Bochner L² fields.
The key point is that almost-everywhere convergence and a uniform bound of
the coefficients imply strong convergence after testing against a fixed
field.  No convergence of products occurs in the hypotheses.
-/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace MichieKing.WeakLimit

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {C : ℝ}

/-- A bounded real-valued scalar field on the cylinder. -/
structure Coeff (μ : Measure X) (C : ℝ) where
  val : X → ℝ
  meas : AEStronglyMeasurable val μ
  bound : ∀ᵐ x ∂μ, ‖val x‖ ≤ C

namespace Coeff

theorem mem (a : Coeff μ C) (f : Lp E 2 μ) :
    MemLp (fun x => a.val x • f x) 2 μ := by
  refine (Lp.memLp f).of_le_mul (c := C) (a.meas.smul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards [a.bound] with x hx
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- The multiplication operator on L² classes. -/
def act (a : Coeff μ C) (f : Lp E 2 μ) : Lp E 2 μ :=
  (a.mem f).toLp _

theorem act_ae (a : Coeff μ C) (f : Lp E 2 μ) :
    ∀ᵐ x ∂μ, (a.act f) x = a.val x • f x :=
  (a.mem f).coeFn_toLp

theorem act_lip (a : Coeff μ C) (f g : Lp E 2 μ) :
    ‖a.act f - a.act g‖ ≤ C * ‖f - g‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (a.act f) (a.act g), Lp.coeFn_sub f g,
    a.act_ae f, a.act_ae g, a.bound] with x h₁ h₂ hf hg ha
  rw [h₁, h₂, Pi.sub_apply, Pi.sub_apply, hf, hg, ← smul_sub, norm_smul]
  exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)

theorem symmetric (a : Coeff μ C) (f g : Lp E 2 μ) :
    inner ℝ (a.act f) g = inner ℝ f (a.act g) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [a.act_ae f, a.act_ae g] with x hf hg
  rw [hf, hg, real_inner_smul_left, real_inner_smul_right]

theorem act_dist_sq (a b : Coeff μ C) (f : Lp E 2 μ) :
    ‖a.act f - b.act f‖ ^ 2 = ∫ x, ‖(a.val x - b.val x) • f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (a.act f) (b.act f), a.act_ae f, b.act_ae f]
    with x h ha hb
  rw [h, Pi.sub_apply, ha, hb, sub_smul, real_inner_self_eq_norm_sq]

/-- Dominated convergence for multiplication by bounded coefficients. -/
theorem act_fixed {a : ℕ → Coeff μ C} {b : Coeff μ C}
    (ha : ∀ᵐ x ∂μ, Tendsto (fun j => (a j).val x) atTop (𝓝 (b.val x)))
    (f : Lp E 2 μ) :
    Tendsto (fun j => (a j).act f) atTop (𝓝 (b.act f)) := by
  let F : ℕ → X → ℝ := fun j x => ‖((a j).val x - b.val x) • f x‖ ^ 2
  have h : Tendsto (fun j => ∫ x, F j x ∂μ) atTop (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => (C + C) ^ 2 * ‖f x‖ ^ 2) ?_ ?_ ?_ ?_
    · intro j
      have hm := (((a j).meas.sub b.meas).smul (Lp.aestronglyMeasurable f)).norm
      simpa only [F, sq] using hm.mul hm
    · exact (Lp.memLp f).norm.integrable_sq.const_mul _
    · intro j
      filter_upwards [(a j).bound, b.bound] with x hx hy
      have hd : ‖(a j).val x - b.val x‖ ≤ C + C :=
        (norm_sub_le _ _).trans (add_le_add hx hy)
      dsimp [F]
      rw [abs_of_nonneg (sq_nonneg _), norm_smul, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hd (norm_nonneg _)) 2
    · filter_upwards [ha] with x hx
      simpa only [F, sub_self, zero_smul, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
        (((hx.sub_const (b.val x)).smul_const (f x)).norm.pow 2)
  have hs : Tendsto (fun j => ‖(a j).act f - b.act f‖ ^ 2) atTop (𝓝 0) := by
    simp only [act_dist_sq, F, integral_zero] at h ⊢
    exact h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

/-- Changing the coefficient and an already strongly converging gradient. -/
theorem act_strong {a : ℕ → Coeff μ C} {b : Coeff μ C}
    (ha : ∀ᵐ x ∂μ, Tendsto (fun j => (a j).val x) atTop (𝓝 (b.val x)))
    {f : ℕ → Lp E 2 μ} {g : Lp E 2 μ} (hf : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun j => (a j).act (f j)) atTop (𝓝 (b.act g)) := by
  have he : Tendsto (fun j => (a j).act (f j) - (a j).act g) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => (a j).act_lip (f j) g) ?_
    simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hf).const_mul C
  simpa only [sub_add_cancel, zero_add] using he.add (act_fixed ha g)

/-- Weak gradient convergence still suffices for the diffusion term. -/
theorem act_weak {a : ℕ → Coeff μ C} {b : Coeff μ C}
    (ha : ∀ᵐ x ∂μ, Tendsto (fun j => (a j).val x) atTop (𝓝 (b.val x)))
    {f : ℕ → Lp E 2 μ} {g : Lp E 2 μ} {K : ℝ} (hK : ∀ j, ‖f j‖ ≤ K)
    (hf : ∀ z, Tendsto (fun j => inner ℝ (f j) z) atTop (𝓝 (inner ℝ g z)))
    (z : Lp E 2 μ) :
    Tendsto (fun j => inner ℝ ((a j).act (f j)) z) atTop (𝓝 (inner ℝ (b.act g) z)) := by
  have he : Tendsto (fun j => inner ℝ (f j) ((a j).act z - b.act z)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _)
      (g := fun j => K * ‖(a j).act z - b.act z‖) ?_ ?_
    · intro j
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hK j) (norm_nonneg _))
    · simpa only [mul_zero] using
        (tendsto_iff_norm_sub_tendsto_zero.mp (act_fixed ha z)).const_mul K
  simp only [symmetric]
  simpa only [inner_sub_right, sub_add_cancel, zero_add] using he.add (hf (b.act z))

end Coeff

/-- An integrated space-time test, with time derivative, spatial gradient,
and initial pairing. The caller chooses the class of admissible tests. -/
structure Test (μ : Measure X) (E : Type*) [NormedAddCommGroup E] where
  dt : Lp ℝ 2 μ
  grad : Lp E 2 μ
  initial : ℝ

/-- Time-integrated density equation on the whole test space, so there is
no separate boundary term for either part of the current. -/
def Balance {B : ℝ} (d : Coeff μ C) (m : Coeff μ B)
    (n : Lp ℝ 2 μ) (gn gv : Lp E 2 μ) (z : Test μ E) : Prop :=
  inner ℝ (d.act gn - m.act gv) z.grad - inner ℝ n z.dt = z.initial

/-- Passage to the limit in the integrated weak formulation. The
density and potential gradient converge strongly, the density gradient
only weakly, and the two bounded coefficient fields converge a.e. -/
theorem balance_limit {B K : ℝ}
    {d : ℕ → Coeff μ C} {D : Coeff μ C}
    {m : ℕ → Coeff μ B} {M : Coeff μ B}
    {n : ℕ → Lp ℝ 2 μ} {nLim : Lp ℝ 2 μ}
    {gn gv : ℕ → Lp E 2 μ} {gnLim gvLim : Lp E 2 μ}
    (hd : ∀ᵐ x ∂μ, Tendsto (fun j => (d j).val x) atTop (𝓝 (D.val x)))
    (hm : ∀ᵐ x ∂μ, Tendsto (fun j => (m j).val x) atTop (𝓝 (M.val x)))
    (hn : Tendsto n atTop (𝓝 nLim)) (hgv : Tendsto gv atTop (𝓝 gvLim))
    (hK : ∀ j, ‖gn j‖ ≤ K)
    (hgn : ∀ z, Tendsto (fun j => inner ℝ (gn j) z) atTop (𝓝 (inner ℝ gnLim z)))
    (z : Test μ E) (h : ∀ j, Balance (d j) (m j) (n j) (gn j) (gv j) z) :
    Balance D M nLim gnLim gvLim z := by
  have hD := Coeff.act_weak hd hK hgn z.grad
  have hM := (Coeff.act_strong hm hgv).inner (𝕜 := ℝ) (tendsto_const_nhds (x := z.grad))
  have ht := hn.inner (𝕜 := ℝ) (tendsto_const_nhds (x := z.dt))
  have hc := (hD.sub hM).sub ht
  simp only [Balance, inner_sub_left] at h ⊢
  exact tendsto_nhds_unique hc ((tendsto_const_nhds (x := z.initial)).congr (fun j => (h j).symm))

/-- For the parabolic relaxation, the potential dissipation bound forces
the residual τ vₜ to vanish strongly in L². -/
theorem residual_tends_zero {τ : ℕ → ℝ} {vt : ℕ → Lp ℝ 2 μ}
    (ht : Tendsto τ atTop (𝓝 0)) (hpos : ∀ j, 0 ≤ τ j)
    (henergy : ∀ j, τ j * ‖vt j‖ ^ 2 ≤ C) :
    Tendsto (fun j => τ j • vt j) atTop (𝓝 0) := by
  have hs : Tendsto (fun j => ‖τ j • vt j‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => sq_nonneg _) (g := fun j => τ j * C) ?_ ?_
    · intro j
      rw [norm_smul, Real.norm_of_nonneg (hpos j), mul_pow, sq (τ j), mul_assoc]
      exact mul_le_mul_of_nonneg_left (henergy j) (hpos j)
    · simpa only [zero_mul] using ht.mul_const C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

/-- Apply any bounded elliptic solution operator to the relaxed source.
For the weak equation below, this is the Dirichlet map ∇(-Δ)⁻¹. -/
theorem elliptic_relaxation {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (G : Lp ℝ 2 μ →L[ℝ] H) {τ : ℕ → ℝ} {vt n : ℕ → Lp ℝ 2 μ}
    {nLim : Lp ℝ 2 μ} {v : ℕ → H}
    (ht : Tendsto τ atTop (𝓝 0)) (hpos : ∀ j, 0 ≤ τ j)
    (henergy : ∀ j, τ j * ‖vt j‖ ^ 2 ≤ C)
    (hn : Tendsto n atTop (𝓝 nLim))
    (hv : ∀ j, v j = G (n j - τ j • vt j)) :
    Tendsto v atTop (𝓝 (G nLim)) := by
  have hs := hn.sub (residual_tends_zero ht hpos henergy)
  rw [sub_zero] at hs
  exact ((G.continuous.tendsto nLim).comp hs).congr fun j => (hv j).symm

section MichieKingLaws

open MichieKing.Pressure

variable {a θ ε K : ℝ}

theorem N_continuous (L : Law) : Continuous L.N := by
  cases L
  · exact continuous_const
  · exact continuous_id

theorem scalar_bounds (L : Law) (ha : 0 < a) (hθ : 0 < θ)
    (he : ε ∈ Set.Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) K) :
    ‖L.D a θ ε s‖ ≤ θ * 2 * 2 ∧ ‖L.mobility a θ ε s‖ ≤ K * 2 := by
  have h : ‖r a θ s + ε‖ ≤ 2 := by
    obtain ⟨hl,hu⟩ := r_bounds ha hθ hs.1
    rw [Real.norm_of_nonneg (add_nonneg hl he.1)]
    exact (add_le_add hu he.2).trans_eq one_add_one_eq_two
  have hb : ‖L.N (r a θ s + ε)‖ ≤ 2 := by
    cases L
    · simp [Law.N]
    · exact h
  unfold Law.D Law.mobility
  rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg hθ.le,
    Real.norm_of_nonneg hs.1]
  exact ⟨mul_le_mul (mul_le_mul_of_nonneg_left h hθ.le) hb (norm_nonneg _)
      (mul_nonneg hθ.le zero_le_two),
    mul_le_mul hs.2 hb (norm_nonneg _) (hs.1.trans hs.2)⟩

/-- On nonnegative densities the continuous extension by the value at
zero agrees almost everywhere with the original slope. -/
theorem measurable_slope (ha : 0 < a) (hθ : 0 < θ)
    {f : Lp ℝ 2 μ} (hf : ∀ᵐ x ∂μ, f x ∈ Set.Icc (0 : ℝ) K) :
    AEStronglyMeasurable (fun x => r a θ (f x)) μ := by
  have h : Continuous (r a θ ∘ (fun s : ℝ => max 0 s)) :=
    (r_continuous ha hθ).comp_continuous (continuous_const.max continuous_id)
      (fun s => le_max_left 0 s)
  apply (h.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)).congr
  filter_upwards [hf] with x hx
  simp only [Function.comp_apply, max_eq_right hx.1]

def diffusion (L : Law) (ha : 0 < a) (hθ : 0 < θ)
    (he : ε ∈ Set.Icc (0 : ℝ) 1)
    {f : Lp ℝ 2 μ} (hf : ∀ᵐ x ∂μ, f x ∈ Set.Icc (0 : ℝ) K) :
    Coeff μ (θ * 2 * 2) where
  val x := L.D a θ ε (f x)
  meas := by
    have h := (measurable_slope ha hθ hf).add_const ε
    exact (h.const_mul θ).mul ((N_continuous L).comp_aestronglyMeasurable h)
  bound := hf.mono fun _ hx => (scalar_bounds L ha hθ he hx).1

def mobility (L : Law) (ha : 0 < a) (hθ : 0 < θ)
    (he : ε ∈ Set.Icc (0 : ℝ) 1)
    {f : Lp ℝ 2 μ} (hf : ∀ᵐ x ∂μ, f x ∈ Set.Icc (0 : ℝ) K) :
    Coeff μ (K * 2) where
  val x := L.mobility a θ ε (f x)
  meas := by
    have h := (measurable_slope ha hθ hf).add_const ε
    exact (Lp.aestronglyMeasurable f).mul ((N_continuous L).comp_aestronglyMeasurable h)
  bound := hf.mono fun _ hx => (scalar_bounds L ha hθ he hx).2

/-- Space-time weak equation with the explicit kinetic constitutive law.
Here ε = 0 denotes the unregularized coefficients. -/
def Equation (L : Law) (a θ ε : ℝ) (n : Lp ℝ 2 μ)
    (gn gv : Lp E 2 μ) (z : Test μ E) : Prop :=
  (∫ x, inner ℝ (L.D a θ ε (n x) • gn x - L.mobility a θ ε (n x) • gv x)
      (z.grad x) ∂μ) - (∫ x, n x * z.dt x ∂μ) = z.initial

theorem equation_iff (L : Law) (ha : 0 < a) (hθ : 0 < θ)
    (he : ε ∈ Set.Icc (0 : ℝ) 1)
    {n : Lp ℝ 2 μ} (hn : ∀ᵐ x ∂μ, n x ∈ Set.Icc (0 : ℝ) K)
    (gn gv : Lp E 2 μ) (z : Test μ E) :
    Equation L a θ ε n gn gv z ↔
      Balance (diffusion L ha hθ he hn) (mobility L ha hθ he hn) n gn gv z := by
  let d := diffusion L ha hθ he hn
  let m := mobility L ha hθ he hn
  have hflux : inner ℝ (d.act gn - m.act gv) z.grad =
      ∫ x, inner ℝ (L.D a θ ε (n x) • gn x - L.mobility a θ ε (n x) • gv x)
        (z.grad x) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (d.act gn) (m.act gv), d.act_ae gn, m.act_ae gv]
      with x h hd hm
    rw [h, Pi.sub_apply, hd, hm]
    rfl
  change _ ↔ inner ℝ (d.act gn - m.act gv) z.grad - inner ℝ n z.dt = z.initial
  rw [hflux, L2.inner_def]
  have hR (u v : ℝ) : inner ℝ u v = u * v := by
    change v * u = u * v
    exact mul_comm _ _
  simp only [Equation, hR]

/-- For either transport law and any fixed space-time test, pass from the
regularized balances to the weak equation with the Dirichlet drift. The
operator `G` stands for the bounded source-to-gradient map. Analytic inputs
include the actual approximating solutions, their compactness subsequence
and the elliptic representation. There is no coupling condition on ε, τ. -/
theorem parabolic_limit (L : Law) (ha : 0 < a) (hθ : 0 < θ)
    (G : Lp ℝ 2 μ →L[ℝ] Lp E 2 μ)
    {eps τ : ℕ → ℝ} (he : ∀ j, eps j ∈ Set.Icc (0 : ℝ) 1)
    (he0 : Tendsto eps atTop (𝓝 0)) (ht : ∀ j, 0 ≤ τ j)
    (ht0 : Tendsto τ atTop (𝓝 0))
    {vt n : ℕ → Lp ℝ 2 μ} {nLim : Lp ℝ 2 μ}
    {gn gv : ℕ → Lp E 2 μ} {gnLim : Lp E 2 μ} {B : ℝ}
    (henergy : ∀ j, τ j * ‖vt j‖ ^ 2 ≤ C)
    (hv : ∀ j, gv j = G (n j - τ j • vt j))
    (hb : ∀ j, ∀ᵐ x ∂μ, n j x ∈ Set.Icc (0 : ℝ) K)
    (hn : Tendsto n atTop (𝓝 nLim))
    (hae : ∀ᵐ x ∂μ, Tendsto (fun j => n j x) atTop (𝓝 (nLim x)))
    (hgnB : ∀ j, ‖gn j‖ ≤ B)
    (hgn : ∀ z, Tendsto (fun j => inner ℝ (gn j) z) atTop (𝓝 (inner ℝ gnLim z)))
    (z : Test μ E)
    (h : ∀ j, Equation L a θ (eps j) (n j) (gn j) (gv j) z) :
    Equation L a θ 0 nLim gnLim (G nLim) z := by
  have hb' : ∀ᵐ x ∂μ, ∀ j, n j x ∈ Set.Icc (0 : ℝ) K := ae_all_iff.mpr hb
  have hlim : ∀ᵐ x ∂μ, nLim x ∈ Set.Icc (0 : ℝ) K := by
    filter_upwards [hb', hae] with x hx hxn
    exact isClosed_Icc.mem_of_tendsto hxn (Eventually.of_forall hx)
  have hr : ∀ᵐ x ∂μ, Tendsto (fun j => r a θ (n j x) + eps j)
      atTop (𝓝 (r a θ (nLim x) + 0)) := by
    filter_upwards [hb', hae, hlim] with x hx hxn hxl
    have hc := (r_continuous ha hθ (nLim x) hxl.1).tendsto
    have hevent : ∀ᶠ j in atTop, n j x ∈ Set.Ici (0 : ℝ) :=
      Eventually.of_forall fun j => (hx j).1
    exact (hc.comp (tendsto_nhdsWithin_iff.mpr ⟨hxn, hevent⟩)).add he0
  have hzero : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hgv := elliptic_relaxation G ht0 ht henergy hn hv
  apply (equation_iff L ha hθ hzero hlim gnLim (G nLim) z).mpr
  refine balance_limit (d := fun j => diffusion L ha hθ (he j) (hb j))
    (m := fun j => mobility L ha hθ (he j) (hb j)) ?_ ?_ hn hgv hgnB hgn z ?_
  · filter_upwards [hr] with x hx
    exact (hx.const_mul θ).mul (((N_continuous L).tendsto _).comp hx)
  · filter_upwards [hr, hae] with x hx hxn
    exact hxn.mul (((N_continuous L).tendsto _).comp hx)
  · intro j
    exact (equation_iff L ha hθ (he j) (hb j) (gn j) (gv j) z).mp (h j)

end MichieKingLaws

end MichieKing.WeakLimit
