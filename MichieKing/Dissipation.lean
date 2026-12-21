import MichieKing.WeakLimit
import MichieKing.Strong

/-!
# Identification of the normalized flux in Section 7

We pass to the weak limit in √m X = D ∇n − m ∇v and identify the
dissipation field on the set of positive mobility. The balance of energies
in Tangent.moving_energy_strong can then exclude any remaining vacuum defect.
-/

noncomputable section
namespace MichieKing.Dissipation
open MeasureTheory Set Filter Pressure WeakLimit
open scoped Topology InnerProductSpace

variable {Q E : Type*} [MeasurableSpace Q] {μ : Measure Q}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a θ K C B : ℝ}

def root (m : Coeff μ C) : Coeff μ (Real.sqrt C) where
  val x := Real.sqrt (m.val x)
  meas := Real.continuous_sqrt.comp_aestronglyMeasurable m.meas
  bound := by
    filter_upwards [m.bound] with x hx
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans hx)

/-- No assumption of convergence of any flux product. All three
multiplications are justified using bounded coefficient fields. -/
theorem normalized_limit (L : Law) (ha : 0 < a) (hθ : 0 < θ)
    {e : ℕ → ℝ} (he : ∀ j, e j ∈ Icc (0 : ℝ) 1) (he0 : Tendsto e atTop (𝓝 0))
    {n : ℕ → Lp ℝ 2 μ} {u : Lp ℝ 2 μ}
    (hn : ∀ j, ∀ᵐ q ∂μ, n j q ∈ Icc 0 K) (hu : ∀ᵐ q ∂μ, u q ∈ Icc 0 K)
    (hc : ∀ᵐ q ∂μ, Tendsto (fun j => n j q) atTop (𝓝 (u q)))
    {gn gv X : ℕ → Lp E 2 μ} {g v Y : Lp E 2 μ}
    (hw : Strong.WeakTo gn g) (hB : ∀ j, ‖gn j‖ ≤ B)
    (hv : Tendsto gv atTop (𝓝 v))
    (hX : Strong.WeakTo X Y) (hC : ∀ j, ‖X j‖ ≤ C)
    (hflux : ∀ j, ∀ᵐ q ∂μ, Real.sqrt (L.mobility a θ (e j) (n j q)) • X j q =
      L.D a θ (e j) (n j q) • gn j q - L.mobility a θ (e j) (n j q) • gv j q) :
    ∀ᵐ q ∂μ, Real.sqrt (L.mobility a θ 0 (u q)) • Y q =
      L.D a θ 0 (u q) • g q - L.mobility a θ 0 (u q) • v q := by
  have hz : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  let d := fun j => diffusion L ha hθ (he j) (hn j)
  let m := fun j => mobility L ha hθ (he j) (hn j)
  let d₀ := diffusion L ha hθ hz hu
  let m₀ := mobility L ha hθ hz hu
  have hr : ∀ᵐ q ∂μ, Tendsto (fun j => r a θ (n j q) + e j)
      atTop (𝓝 (r a θ (u q) + 0)) := by
    filter_upwards [ae_all_iff.mpr hn, hu, hc] with q hq h0 h
    have hh := (r_continuous ha hθ (u q) h0.1).tendsto
    have hpos : ∀ᶠ j in atTop, n j q ∈ Ici (0 : ℝ) :=
      Eventually.of_forall fun j => (hq j).1
    exact (hh.comp (tendsto_nhdsWithin_iff.mpr ⟨h,hpos⟩)).add he0
  have hd : ∀ᵐ q ∂μ, Tendsto (fun j => (d j).val q) atTop (𝓝 (d₀.val q)) := by
    filter_upwards [hr] with q h
    exact (h.const_mul θ).mul (((N_continuous L).tendsto _).comp h)
  have hm : ∀ᵐ q ∂μ, Tendsto (fun j => (m j).val q) atTop (𝓝 (m₀.val q)) := by
    filter_upwards [hr,hc] with q h h'
    exact h'.mul (((N_continuous L).tendsto _).comp h)
  have hs : ∀ᵐ q ∂μ, Tendsto (fun j => (root (m j)).val q) atTop
      (𝓝 ((root m₀).val q)) := hm.mono fun _ h => h.sqrt
  have hh (j) : (root (m j)).act (X j) = (d j).act (gn j) - (m j).act (gv j) := by
    apply Lp.ext
    filter_upwards [(root (m j)).act_ae (X j), (d j).act_ae (gn j), (m j).act_ae (gv j),
        Lp.coeFn_sub ((d j).act (gn j)) ((m j).act (gv j)), hflux j] with q h₁ h₂ h₃ h₄ h
    rw [h₁,h₄,Pi.sub_apply,h₂,h₃]
    exact h
  have hid : (root m₀).act Y = d₀.act g - m₀.act v := by
    apply ext_inner_right ℝ
    intro z
    have hp := Coeff.act_weak hs hC hX z
    simp only [hh, inner_sub_left] at hp
    rw [inner_sub_left]
    exact tendsto_nhds_unique hp ((Coeff.act_weak hd hB hw z).sub
      ((Coeff.act_strong hm hv).inner (𝕜 := ℝ) (tendsto_const_nhds (x := z))))
  filter_upwards [(root m₀).act_ae Y, d₀.act_ae g, m₀.act_ae v,
      Lp.coeFn_sub (d₀.act g) (m₀.act v)] with q h₁ h₂ h₃ h₄
  rw [hid,h₄,Pi.sub_apply,h₂,h₃] at h₁
  exact h₁.symm

/-- Agreement on the support of the target field, including a time cutoff.
Division at zero uses the zero convention. -/
theorem cut_agreement {m : Q → ℝ} {Y z : Lp E 2 μ} {J : Q → E}
    {clock : Q → ℝ} {t : ℝ}
    (h : ∀ᵐ q ∂μ, Real.sqrt (m q) • Y q = J q)
    (hz : ∀ᵐ q ∂μ, z q = if clock q < t then (Real.sqrt (m q))⁻¹ • J q else 0) :
    (∀ᵐ q ∂μ, t ≤ clock q → z q = 0) ∧ (∀ᵐ q ∂μ, z q ≠ 0 → Y q = z q) := by
  constructor
  · filter_upwards [hz] with q hq ht
    exact hq.trans (if_neg (not_lt.mpr ht))
  · filter_upwards [h,hz] with q hq he hne
    split at he
    · rw [← hq, smul_smul] at he
      by_cases hp : Real.sqrt (m q) = 0
      · exact (hne (by simpa [hp] using he)).elim
      · simpa only [inv_mul_cancel₀ hp, one_smul] using he.symm
    · exact (hne he).elim

end MichieKing.Dissipation
