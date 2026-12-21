import MichieKing.Strong
import MichieKing.Coefficients

/-!
# The second entropy in Sections 5 and 7

We integrate the ordinary Taylor kernel against 1/D on (0,K], K≥1.
The representation treats the singular endpoint and both laws in one proof.
The domain of integration is a real interval in density space, not the
physical domain. The final statement integrates the resulting scalar law
over an arbitrary finite spatial measure.
-/
noncomputable section
namespace MichieKing.Second
open Real MeasureTheory Set Filter Pressure
open scoped Topology

variable {a θ ε s z K : ℝ} {e : ℕ → ℝ}

def weight (s z : ℝ) : ℝ :=
  if z ≤ 1 then max (z - s) 0 else max (s - z) 0

def kernel (L : Law) (a θ ε s z : ℝ) : ℝ :=
  weight s z / L.D a θ ε z

/-- Twice-integrated reciprocal diffusion, normalized at density one:
for s≤1 this integrates (z−s)/D on (s,1] and for s≥1 it integrates
(s−z)/D on (1,s]. This definition is used only for 0≤s≤K and K≥1. -/
def entropy (L : Law) (a θ K ε s : ℝ) : ℝ :=
  ∫ z in Ioc 0 K, kernel L a θ ε s z

theorem at_one (L : Law) (a θ K ε : ℝ) : entropy L a θ K ε 1 = 0 := by
  have hw (z : ℝ) : weight 1 z = 0 := by
    unfold weight
    split
    · exact max_eq_right (by linarith)
    · exact max_eq_right (by linarith)
  simp [entropy, kernel, hw]

theorem weight_bound (hK : 1 ≤ K) (hs : s ∈ Icc 0 K) (hz : 0 < z) :
    0 ≤ weight s z ∧ weight s z ≤ K * z := by
  have hK0 : 0 ≤ K := by linarith
  have hp := mul_nonneg hK0 hz.le
  unfold weight
  split
  · exact ⟨le_max_right _ _, max_le (by nlinarith [hs.1]) hp⟩
  · exact ⟨le_max_right _ _, max_le (by nlinarith [hs.2]) hp⟩

theorem posD (L : Law) (ha : 0 < a) (hθ : 0 < θ) (he : 0 ≤ ε) (hz : 0 < z) :
    0 < L.D a θ ε z := by
  have hr := r_pos ha hθ hz
  exact lt_of_lt_of_le (by positivity) (diff_lower L ha hθ he hz.le)

theorem kernel_bound (L : Law) (ha : 0 < a) (hθ : 0 < θ) (hK : 1 ≤ K)
    (he : 0 ≤ ε) (hs : s ∈ Icc 0 K) (hz : z ∈ Ioc 0 K) :
    ‖kernel L a θ ε s z‖ ≤ K * bound a θ K / θ := by
  obtain ⟨hw, hw'⟩ := weight_bound hK hs hz.1
  have hd := posD L ha hθ he hz.1
  rw [kernel, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hw hd.le), div_eq_mul_one_div]
  calc
    _ ≤ (K * z) * (bound a θ K / (θ*z)) :=
      mul_le_mul hw' (second_entropy_curvature L ha hθ he hz.1 hz.2)
        (by positivity) (hw.trans hw')
    _ = _ := by have := hz.1; field_simp

theorem kernel_measurable (L : Law) (ha : 0 < a) (hθ : 0 < θ) (ε s K : ℝ) :
    AEStronglyMeasurable (kernel L a θ ε s) (volume.restrict (Ioc 0 K)) := by
  have hw : Measurable (weight s) := by
    unfold weight
    exact Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)
  have hc : ContinuousOn (r a θ) (Ioc 0 K) :=
    (r_continuous ha hθ).mono (fun _ hz => hz.1.le)
  have hd : ContinuousOn (L.D a θ ε) (Ioc 0 K) := by
    have hrs := hc.add (continuousOn_const (c := ε))
    cases L
    · exact (continuousOn_const.mul hrs).mul continuousOn_const
    · exact (continuousOn_const.mul hrs).mul hrs
  exact (hw.aemeasurable.div (hd.aemeasurable measurableSet_Ioc)).aestronglyMeasurable

def rect (K : ℝ) : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 K

/-- Joint continuity, including ε=s=0, by an integrable majorant independent
of both parameters. -/
theorem joint (L : Law) (ha : 0 < a) (hθ : 0 < θ) (hK : 1 ≤ K) :
    ContinuousOn (fun p : ℝ × ℝ => entropy L a θ K p.1 p.2) (rect K) := by
  refine continuousOn_of_dominated
    (μ := volume.restrict (Ioc (0 : ℝ) K))
    (F := fun p : ℝ × ℝ => kernel L a θ p.1 p.2)
    (bound := fun _ => K * bound a θ K / θ) ?_ ?_ (integrable_const _) ?_
  · exact fun p _ => kernel_measurable L ha hθ _ _ _
  · intro p hp
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact kernel_bound L ha hθ hK hp.1.1 hp.2 hz
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    have hw : Continuous (fun p : ℝ × ℝ => weight p.2 z) := by
      unfold weight
      by_cases h : z ≤ 1
      · simp only [if_pos h]; fun_prop
      · simp only [if_neg h]; fun_prop
    have hd : Continuous (fun p : ℝ × ℝ => L.D a θ p.1 z) := by
      cases L <;> simp only [Law.D, Law.N] <;> fun_prop
    exact hw.continuousOn.div hd.continuousOn fun _ hp => (posD L ha hθ hp.1.1 hz.1).ne'

theorem continuous (L : Law) (ha : 0 < a) (hθ : 0 < θ) (hK : 1 ≤ K)
    (he : ε ∈ Icc (0 : ℝ) 1) : ContinuousOn (entropy L a θ K ε) (Icc 0 K) := by
  exact (joint L ha hθ hK).comp (g := fun p => entropy L a θ K p.1 p.2)
    (f := fun s => (ε,s)) (by fun_prop) (fun _ hs => ⟨he,hs⟩)

theorem uniform (L : Law) (ha : 0 < a) (hθ : 0 < θ) (hK : 1 ≤ K)
    (he : ∀ j, e j ∈ Icc (0 : ℝ) 1) (he0 : Tendsto e atTop (𝓝 0)) :
    TendstoUniformlyOn (fun j => entropy L a θ K (e j))
      (entropy L a θ K 0) atTop (Icc 0 K) := by
  have hc : IsCompact (rect K) := isCompact_Icc.prod isCompact_Icc
  have hu := hc.uniformContinuousOn_of_continuous (joint L ha hθ hK)
  refine Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_
  obtain ⟨η,hη,h⟩ := Metric.uniformContinuousOn_iff.mp hu δ hδ
  filter_upwards [Metric.tendsto_nhds.mp he0 η hη] with j hj
  intro s hs
  apply h (0,s) ⟨⟨le_rfl, zero_le_one⟩,hs⟩ (e j,s) ⟨he j,hs⟩
  rw [Prod.dist_eq, dist_self, dist_comm]
  exact max_lt hj hη

/-- This discharges the endpoint term of (5.3) at either time. -/
theorem endpoint {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (L : Law) (ha : 0 < a) (hθ : 0 < θ) (hK : 1 ≤ K)
    (he : ∀ j, e j ∈ Icc (0 : ℝ) 1) (he0 : Tendsto e atTop (𝓝 0))
    {x : Lp ℝ 2 μ} {n : ℕ → Lp ℝ 2 μ}
    (hx : ∀ᵐ q ∂μ, x q ∈ Icc 0 K) (hn : ∀ j, ∀ᵐ q ∂μ, n j q ∈ Icc 0 K)
    (ht : Tendsto n atTop (𝓝 x)) :
    Tendsto (fun j => ∫ q, entropy L a θ K (e j) (n j q) ∂μ) atTop
      (𝓝 (∫ q, entropy L a θ K 0 (x q) ∂μ)) :=
  Strong.endpoint_entropy (continuous L ha hθ hK ⟨le_rfl, zero_le_one⟩)
    (fun j => continuous L ha hθ hK (he j)) (uniform L ha hθ hK he he0) hx hn ht

end MichieKing.Second
