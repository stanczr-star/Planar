import MichieKing.Strong
import MichieKing.WeakLimit
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# A conditional existence theorem on a finite cylinder

The distributional gradient is encoded by testing against a prescribed dense
set of vector fields and the corresponding scalar divergences. The evolution
equation is tested separately, with the supplied initial-data pairing.
There is no assumption that the approximate gradients converge. A bound on
their norms, strong precompactness of the approximate densities, and the
gradient tests suffice. Construction of the approximations, density of the
test fields and space-time compactness remain external analytic inputs.
-/
noncomputable section
namespace MichieKing.Cylinder
open MeasureTheory Set Filter WeakLimit
open scoped Topology InnerProductSpace

section Riesz
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- From convergence on a dense test set and boundedness, construct a weak
limit using the Riesz representation theorem. -/
theorem weak_limit_of_tests {f : ℕ → H} {B : ℝ} {S : Set H}
    (hb : ∀ j, ‖f j‖ ≤ B) (hd : Dense S)
    (ht : ∀ z ∈ S, ∃ t : ℝ, Tendsto (fun j => ⟪f j,z⟫_ℝ) atTop (𝓝 t)) :
    ∃ g : H, Strong.WeakTo f g := by
  have hn : 0 ≤ B := (norm_nonneg _).trans (hb 0)
  have he (y : H) : ∃ t : ℝ, Tendsto (fun j => ⟪f j,y⟫_ℝ) atTop (𝓝 t) := by
    apply cauchySeq_tendsto_of_complete
    refine Metric.cauchySeq_iff.mpr fun δ hδ => ?_
    have hpos : 0 < 2*B + 1 := by positivity
    obtain ⟨z,hz,hclose⟩ := hd.exists_dist_lt y (div_pos (half_pos hδ) hpos)
    obtain ⟨t,htz⟩ := ht z hz
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp htz.cauchySeq _ (half_pos hδ)
    refine ⟨N, fun i hi j hj => ?_⟩
    have hz' := hN i hi j hj
    rw [dist_eq_norm, ← inner_sub_left] at hz' ⊢
    rw [dist_eq_norm, lt_div_iff₀ hpos, mul_comm] at hclose
    have hnorm : ‖f i - f j‖ ≤ 2*B+1 :=
      (norm_sub_le _ _).trans (by linarith [hb i,hb j])
    have hsmall := (norm_inner_le_norm (𝕜 := ℝ) (f i-f j) (y-z)).trans_lt
      ((mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)).trans_lt hclose)
    calc
      _ = ‖⟪f i-f j,y-z⟫_ℝ + ⟪f i-f j,z⟫_ℝ‖ := by
        rw [inner_sub_right, sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ < δ := by linarith
  choose L hL using he
  let T : H →ₗ[ℝ] ℝ := {
    toFun := L
    map_add' := by
      intro x y
      apply tendsto_nhds_unique (hL (x+y))
      simpa only [inner_add_right] using (hL x).add (hL y)
    map_smul' := by
      intro c x
      apply tendsto_nhds_unique (hL (c • x))
      simpa only [real_inner_smul_right, RingHom.id_apply, smul_eq_mul] using
        (hL x).const_mul c }
  have hT (y : H) : ‖T y‖ ≤ B * ‖y‖ := by
    apply le_of_tendsto' (hL y).norm
    exact fun j => (norm_inner_le_norm (f j) y).trans
      (mul_le_mul_of_nonneg_right (hb j) (norm_nonneg _))
  refine ⟨(InnerProductSpace.toDual ℝ H).symm (T.mkContinuous B hT), fun y => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact hL y
end Riesz

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A scalar density with its distributional gradient, relative to a
specified set of (vector field, divergence) pairs. -/
def HasGradient (S : Set (Lp E 2 μ × Lp ℝ 2 μ)) (n : Lp ℝ 2 μ) (g : Lp E 2 μ) :=
  ∀ p ∈ S, ⟪g,p.1⟫_ℝ = -⟪n,p.2⟫_ℝ

theorem gradient_limit {S : Set (Lp E 2 μ × Lp ℝ 2 μ)}
    (hd : Dense (Prod.fst '' S)) {n : ℕ → Lp ℝ 2 μ} {g : ℕ → Lp E 2 μ}
    {x : Lp ℝ 2 μ} {B : ℝ} (hb : ∀ j, ‖g j‖ ≤ B)
    (hx : Tendsto n atTop (𝓝 x)) (h : ∀ j, HasGradient S (n j) (g j)) :
    ∃ v, HasGradient S x v ∧ Strong.WeakTo g v := by
  have hh (p) (hp : p ∈ S) :
      Tendsto (fun j => ⟪g j,p.1⟫_ℝ) atTop (𝓝 (-⟪x,p.2⟫_ℝ)) :=
    (hx.inner (𝕜 := ℝ) (tendsto_const_nhds (x := p.2))).neg.congr
      fun j => (h j p hp).symm
  obtain ⟨v,hv⟩ := weak_limit_of_tests hb hd (by
    rintro z ⟨p,hp,rfl⟩
    exact ⟨_, hh p hp⟩)
  exact ⟨v, fun p hp => tendsto_nhds_unique (hv p.1) (hh p hp), hv⟩

/-- Finite-cylinder conclusion, with the actual kinetic flux.
Choose S as the smooth compactly supported vector tests paired with their
divergences. Choose Z as the time/space derivatives and initial-data pairing
of all admissible tests, including those touching the spatial boundary.
G models the Dirichlet inverse followed by the spatial gradient. -/
def Solves (L : Law) (a θ K : ℝ) (G : Lp ℝ 2 μ →L[ℝ] Lp E 2 μ)
    (S : Set (Lp E 2 μ × Lp ℝ 2 μ)) (Z : Set (Test μ E))
    (n : Lp ℝ 2 μ) (g : Lp E 2 μ) :=
  (∀ᵐ x ∂μ, n x ∈ Icc 0 K) ∧ HasGradient S n g ∧
  ∀ z ∈ Z, Equation L a θ 0 n g (G n) z

/-- Existence **conditional** on the approximation and compactness inputs
from Sections 3–5. Neither the limit density nor any convergence of its
gradient is an input. -/
theorem exists_limit (L : Law) {a θ K C B : ℝ} (ha : 0 < a) (hθ : 0 < θ)
    (G : Lp ℝ 2 μ →L[ℝ] Lp E 2 μ)
    {S : Set (Lp E 2 μ × Lp ℝ 2 μ)} (hd : Dense (Prod.fst '' S))
    (Z : Set (Test μ E)) {e τ : ℕ → ℝ}
    (he : ∀ j, e j ∈ Icc (0 : ℝ) 1) (he0 : Tendsto e atTop (𝓝 0))
    (ht : ∀ j, 0 ≤ τ j) (ht0 : Tendsto τ atTop (𝓝 0))
    {vt n : ℕ → Lp ℝ 2 μ} {gn gv : ℕ → Lp E 2 μ}
    (hcompact : IsCompact (closure (range n)))
    (hb : ∀ j, ∀ᵐ x ∂μ, n j x ∈ Icc 0 K)
    (hg : ∀ j, HasGradient S (n j) (gn j))
    (hgB : ∀ j, ‖gn j‖ ≤ B) (henergy : ∀ j, τ j * ‖vt j‖ ^ 2 ≤ C)
    (hv : ∀ j, gv j = G (n j - τ j • vt j))
    (hap : ∀ j, ∀ z ∈ Z, Equation L a θ (e j) (n j) (gn j) (gv j) z) :
    ∃ (x : Lp ℝ 2 μ) (g : Lp E 2 μ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (n ∘ φ) atTop (𝓝 x) ∧ Strong.WeakTo (gn ∘ φ) g ∧
      Tendsto (gv ∘ φ) atTop (𝓝 (G x)) ∧ Solves L a θ K G S Z x g := by
  obtain ⟨x, _, ψ,hψ,hx⟩ := hcompact.tendsto_subseq
    (fun j => subset_closure (mem_range_self j : n j ∈ range n))
  obtain ⟨χ,hχ,hae⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
  let φ := ψ ∘ χ
  have hφ : StrictMono φ := hψ.comp hχ
  have hx' : Tendsto (n ∘ φ) atTop (𝓝 x) := hx.comp hχ.tendsto_atTop
  obtain ⟨g,hg',hw⟩ := gradient_limit (g := gn ∘ φ) hd
    (fun j => hgB (φ j)) hx' (fun j => hg (φ j))
  have hτ : Tendsto (τ ∘ φ) atTop (𝓝 0) := ht0.comp hφ.tendsto_atTop
  have hv' : Tendsto (gv ∘ φ) atTop (𝓝 (G x)) :=
    elliptic_relaxation (vt := vt ∘ φ) G hτ (fun j => ht (φ j))
      (fun j => henergy (φ j)) hx' (fun j => hv (φ j))
  refine ⟨x,g,φ,hφ,hx',hw,hv',?_,hg',?_⟩
  · filter_upwards [ae_all_iff.mpr hb, hae] with q hq hlim
    exact isClosed_Icc.mem_of_tendsto hlim (.of_forall fun j => hq (φ j))
  · intro z hz
    exact parabolic_limit (n := n ∘ φ) (vt := vt ∘ φ) (gn := gn ∘ φ)
      (gv := gv ∘ φ) L ha hθ G (fun j => he (φ j)) (he0.comp hφ.tendsto_atTop)
      (fun j => ht (φ j)) hτ (fun j => henergy (φ j)) (fun j => hv (φ j))
      (fun j => hb (φ j)) hx' hae (fun j => hgB (φ j)) hw z (fun j => hap (φ j) z hz)

end MichieKing.Cylinder
