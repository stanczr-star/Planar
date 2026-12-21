import MichieKing.Strong
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Long-time limits of the planar Michie--King evolution (Section 8)

The state space is a metric space, e.g. the strong L² space. A function on
the nonnegative half-line is represented by a function on ℝ, with **no**
hypotheses on its values before zero. The statement `ExtractsInto` isolates
the PDE step of extracting a subsequence of arbitrary times going to
infinity and identifying a stationary limit. The result `largeTime`
proves the remaining conclusions, including relative compactness of the
full orbit. The criterion `extracts_of_windows` derives the input from the
energy estimates, compactness of comparison profiles, identification of
vanishing-flux limits and a transfer principle. The latter follows from
`transfer_of_entropy_tangent` using dense tests and the strong-convergence
lemma for the convex entropy in the companion module.
-/

open Filter Set
open scoped Topology

namespace MichieKing.Omega

variable {X : Type*} [MetricSpace X] {u : ℝ → X} {E : Set X}

/-- The positive-time orbit, including the initial value. -/
def orbit (u : ℝ → X) : Set X := u '' Ici 0

/-- All cluster points at large positive times. -/
def limitSet (u : ℝ → X) : Set X := {x | MapClusterPt x atTop u}

/-- The subsequence conclusion of the analytic part of Section 8. -/
def ExtractsInto (u : ℝ → X) (E : Set X) : Prop :=
  ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
    ∃ x ∈ E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto ((u ∘ t) ∘ φ) atTop (𝓝 x)

/-- A compact family of good profiles suffices. For the paper take
`v t = n (s t)` with `s t ∈ [t,t+1]`. The two transfer arguments concern
zero flux and recovery of strong convergence at the original times. -/
theorem of_goodTimes {v : ℝ → X} {K : Set X} (hK : IsCompact K)
    (hv : ∀ᶠ t in atTop, v t ∈ K)
    (stationary : ∀ (t : ℕ → ℝ) (x : X), Tendsto t atTop atTop →
      Tendsto (v ∘ t) atTop (𝓝 x) → x ∈ E)
    (transfer : ∀ (t : ℕ → ℝ) (x : X), Tendsto t atTop atTop →
      Tendsto (v ∘ t) atTop (𝓝 x) → Tendsto (u ∘ t) atTop (𝓝 x)) :
    ExtractsInto u E := by
  intro t ht
  obtain ⟨x, _, φ, hφ, hlim⟩ :=
    hK.tendsto_subseq' (x := v ∘ t) (ht.eventually hv).frequently
  have htφ := ht.comp hφ.tendsto_atTop
  exact ⟨x, stationary (t ∘ φ) x htφ hlim, φ, hφ, transfer (t ∘ φ) x htφ hlim⟩

/-- The filter definition agrees with the sequential definition in the paper. -/
theorem mem_limitSet_iff {x : X} :
    x ∈ limitSet u ↔ ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
        Tendsto (u ∘ t) atTop (𝓝 x) := by
  constructor
  · intro hx
    change NeBot (𝓝 x ⊓ map u atTop) at hx
    rw [← Filter.push_pull', map_neBot_iff] at hx
    obtain ⟨t, ht⟩ := exists_seq_tendsto (comap u (𝓝 x) ⊓ atTop)
    rw [tendsto_inf, tendsto_comap_iff] at ht
    exact ⟨t, ht.2, ht.1⟩
  · rintro ⟨t, ht, h⟩
    exact MapClusterPt.of_comp ht h.mapClusterPt

/-- An independent identification as the intersection of closed tails. -/
theorem limitSet_eq_iInter (u : ℝ → X) :
    limitSet u = ⋂ r : ℝ, closure (u '' Ici r) := by
  ext x
  constructor
  · intro hx
    change MapClusterPt x atTop u at hx
    exact mem_iInter.mpr fun r =>
      hx.clusterPt.mem_closure_of_mem _ (image_mem_map (Ici_mem_atTop r))
  · intro hx
    change ClusterPt x (map u atTop)
    refine clusterPt_iff_forall_mem_closure.mpr ?_
    intro s hs
    obtain ⟨r, hr⟩ := mem_atTop_sets.mp (mem_map.mp hs)
    apply closure_mono _ (mem_iInter.mp hx r)
    rintro _ ⟨a, ha, rfl⟩
    exact hr a ha

theorem limitSet_closed (u : ℝ → X) : IsClosed (limitSet u) :=
  isClosed_setOf_clusterPt

theorem limitSet_subset_closure (u : ℝ → X) : limitSet u ⊆ closure (orbit u) := by
  rw [limitSet_eq_iInter]
  exact iInter_subset _ 0

theorem ExtractsInto.subset (h : ExtractsInto u E) : limitSet u ⊆ E := by
  intro x hx
  obtain ⟨t, ht, htx⟩ := mem_limitSet_iff.mp hx
  obtain ⟨y, hy, φ, hφ, hφy⟩ := h t ht
  exact (tendsto_nhds_unique (htx.comp hφ.tendsto_atTop) hφy).symm ▸ hy

/-- A sequence of times is either frequently bounded above, in which
case continuity on a compact interval applies, or tends to infinity. -/
theorem ExtractsInto.orbit_subseq (h : ExtractsInto u E) (hc : ContinuousOn u (Ici 0))
    (t : ℕ → ℝ) (ht : ∀ n, 0 ≤ t n) :
    ∃ x, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto ((u ∘ t) ∘ φ) atTop (𝓝 x) := by
  by_cases ht' : Tendsto t atTop atTop
  · obtain ⟨x, _, hsub⟩ := h t ht'
    exact ⟨x, hsub⟩
  · rw [tendsto_atTop, not_forall] at ht'
    obtain ⟨r, hr⟩ := ht'
    have hfreq : ∃ᶠ n in atTop, (u ∘ t) n ∈ u '' Icc 0 r :=
      (not_eventually.mp hr).mono fun n hn =>
        ⟨t n, ⟨ht n, (not_le.mp hn).le⟩, rfl⟩
    have hcpt := (isCompact_Icc (a := 0) (b := r)).image_of_continuousOn
      (hc.mono Icc_subset_Ici_self)
    obtain ⟨x, _, hsub⟩ := hcpt.tendsto_subseq' hfreq
    exact ⟨x, hsub⟩

/-- From subsequences in the orbit to compactness of its closure.
Approximate the nth point in the closure by an orbit point within εₙ. -/
theorem ExtractsInto.orbit_compact (h : ExtractsInto u E) (hc : ContinuousOn u (Ici 0)) :
    IsCompact (closure (orbit u)) := by
  apply IsSeqCompact.isCompact
  intro z hz
  obtain ⟨ε, _, hpos, hε⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have happ (n : ℕ) : ∃ t : ℝ, 0 ≤ t ∧ dist (u t) (z n) < ε n := by
    obtain ⟨_, ⟨t, ht, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp (hz n) (ε n) (hpos n)
    exact ⟨t, ht, (dist_comm _ _).trans_lt hd⟩
  choose t ht hdist using happ
  obtain ⟨x, φ, hφ, hlim⟩ := h.orbit_subseq hc t ht
  have hx : x ∈ closure (orbit u) := isClosed_closure.mem_of_tendsto hlim
    (Eventually.of_forall fun n => subset_closure ⟨t (φ n), ht (φ n), rfl⟩)
  refine ⟨x, hx, φ, hφ, hlim.congr_dist ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hε.comp hφ.tendsto_atTop) (fun _ => dist_nonneg) (fun n => (hdist (φ n)).le)

theorem limitSet_compact (hk : IsCompact (closure (orbit u))) :
    IsCompact (limitSet u) :=
  hk.of_isClosed_subset (limitSet_closed u) (limitSet_subset_closure u)

private theorem eventually_in_closure (u : ℝ → X) :
    ∀ᶠ t in atTop, u t ∈ closure (orbit u) :=
  (eventually_ge_atTop (0 : ℝ)).mono fun t ht => subset_closure ⟨t, ht, rfl⟩

theorem limitSet_nonempty (hk : IsCompact (closure (orbit u))) :
    (limitSet u).Nonempty := by
  obtain ⟨x, _, hx⟩ := hk.exists_mapClusterPt_of_frequently
    (eventually_in_closure u).frequently
  exact ⟨x, hx⟩

/-- Every open neighbourhood of the whole limit set eventually contains
the entire orbit tail. -/
theorem eventually_in_open (hk : IsCompact (closure (orbit u)))
    {U : Set X} (hU : IsOpen U) (hsub : limitSet u ⊆ U) :
    ∀ᶠ t in atTop, u t ∈ U := by
  by_contra h
  have hfreq : ∃ᶠ t in atTop, u t ∈ closure (orbit u) ∩ Uᶜ :=
    (eventually_in_closure u).and_frequently (not_eventually.mp h)
  obtain ⟨x, hx, hcluster⟩ :=
    (hk.inter_right hU.isClosed_compl).exists_mapClusterPt_of_frequently hfreq
  exact hx.2 (hsub hcluster)

/-- The disjoint neighbourhoods of a hypothetical separation of the
limit set would disconnect a late tail of the continuous trajectory. -/
theorem limitSet_connected (hc : ContinuousOn u (Ici 0))
    (hk : IsCompact (closure (orbit u))) : IsConnected (limitSet u) := by
  refine ⟨limitSet_nonempty hk, ?_⟩
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed (limitSet_closed u)]
  intro a b ha hb hcover hdisj
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := normal_separation ha hb hdisj
  have htail := eventually_in_open hk (hU.union hV)
    (hcover.trans (union_subset_union haU hbV))
  obtain ⟨r, hr⟩ := eventually_atTop.1 (htail.and (eventually_ge_atTop 0))
  have h0 : 0 ≤ r := (hr r le_rfl).2
  have hpc : IsPreconnected (u '' Ici r) :=
    isPreconnected_Ici.image u (hc.mono (Ici_subset_Ici.mpr h0))
  have hsub : u '' Ici r ⊆ U ∪ V := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hr t ht).1
  rcases hpc.subset_or_subset hU hV hUV hsub with hleft | hright
  · left
    intro x hx
    refine (hcover hx).resolve_right ?_
    intro hxb
    have hfreq := mapClusterPt_iff_frequently.mp
      (show MapClusterPt x atTop u from hx) V (hV.mem_nhds (hbV hxb))
    exact hfreq ((eventually_ge_atTop r).mono fun t ht =>
      fun htv => disjoint_left.mp hUV (hleft ⟨t, ht, rfl⟩) htv)
  · right
    intro x hx
    refine (hcover hx).resolve_left ?_
    intro hxa
    have hfreq := mapClusterPt_iff_frequently.mp
      (show MapClusterPt x atTop u from hx) U (hU.mem_nhds (haU hxa))
    exact hfreq ((eventually_ge_atTop r).mono fun t ht =>
      fun htu => disjoint_left.mp hUV htu (hright ⟨t, ht, rfl⟩))

theorem distance_tends_to_zero (hk : IsCompact (closure (orbit u))) :
    Tendsto (fun t => Metric.infDist (u t) (limitSet u)) atTop (𝓝 0) := by
  refine tendsto_def.mpr ?_
  intro s hs
  obtain ⟨v, hvs, hv, h0⟩ := mem_nhds_iff.mp hs
  have hsub : limitSet u ⊆ (fun x => Metric.infDist x (limitSet u)) ⁻¹' v := by
    intro x hx
    change Metric.infDist x (limitSet u) ∈ v
    rwa [Metric.infDist_zero_of_mem hx]
  have h := eventually_in_open hk
    (hv.preimage (Metric.continuous_infDist_pt (limitSet u))) hsub
  exact h.mono fun _ hx => hvs hx

/-- If all candidate equilibria are isolated, only one of them can occur
as a cluster point and the entire trajectory converges to it. -/
theorem converge_of_isolated (hc : ContinuousOn u (Ici 0))
    (hk : IsCompact (closure (orbit u))) (hE : limitSet u ⊆ E)
    (hiso : ∀ x ∈ E, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ E ∩ U ⊆ {x}) :
    ∃ x ∈ E, limitSet u = {x} ∧ Tendsto u atTop (𝓝 x) := by
  obtain ⟨x, hx⟩ := limitSet_nonempty hk
  obtain ⟨U, hU, hxU, hsing⟩ := hiso x (hE hx)
  have hsub : limitSet u ⊆ {x} := by
    intro y hy
    by_contra hn
    obtain ⟨z, hz, hzU, hz'⟩ := (limitSet_connected hc hk).2 U {x}ᶜ hU
      isClosed_singleton.isOpen_compl (by
        intro w hw
        by_cases hwx : w = x
        · exact Or.inl (hwx.symm ▸ hxU)
        · exact Or.inr hwx)
      ⟨x, hx, hxU⟩ ⟨y, hy, hn⟩
    exact hz' (hsing ⟨hE hz, hzU⟩)
  exact ⟨x, hE hx, Subset.antisymm hsub (singleton_subset_iff.mpr hx),
    hk.tendsto_nhds_of_unique_mapClusterPt (eventually_in_closure u)
      fun _ _ hcluster => hsub hcluster⟩

/-- A continuous energy along the compact orbit has the same value at
all limit points once its value along the curve has a limit. -/
theorem energy_constant {F : X → ℝ} {a : ℝ}
    (hF : ContinuousOn F (closure (orbit u)))
    (hlim : Tendsto (F ∘ u) atTop (𝓝 a)) {x : X} (hx : x ∈ limitSet u) :
    F x = a := by
  obtain ⟨t, ht, htx⟩ := mem_limitSet_iff.mp hx
  have hmem : ∀ᶠ n in atTop, (u ∘ t) n ∈ closure (orbit u) :=
    ht.eventually (eventually_in_closure u)
  have h := hF x (limitSet_subset_closure u hx)
  exact tendsto_nhds_unique (h.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨htx, hmem⟩))
    (hlim.comp ht)

/-- Topological part of Theorem 2. The only analytic input beyond continuity
is `ExtractsInto u E`. No topology or compactness of E is assumed. -/
theorem largeTime (hc : ContinuousOn u (Ici 0)) (h : ExtractsInto u E) :
    IsCompact (closure (orbit u)) ∧ IsCompact (limitSet u) ∧ IsConnected (limitSet u) ∧
    limitSet u ⊆ E ∧
    Tendsto (fun t => Metric.infDist (u t) (limitSet u)) atTop (𝓝 0) ∧
    ((∀ x ∈ E, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ E ∩ U ⊆ {x}) →
      ∃ x ∈ E, limitSet u = {x} ∧ Tendsto u atTop (𝓝 x)) := by
  have hk := h.orbit_compact hc
  exact ⟨hk, limitSet_compact hk, limitSet_connected hc hk, h.subset,
    distance_tends_to_zero hk, converge_of_isolated hc hk h.subset⟩


section Selection
open MeasureTheory

/-- An integrable quantity is at most its average at some point outside
any specified exceptional null set. -/
private theorem select_ae {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {P : ℝ → Prop} (hf : Integrable f μ) (hp : ∀ᵐ x ∂μ, P x) :
    ∃ x, P x ∧ f x ≤ ∫ y, f y ∂μ := by
  obtain ⟨x, hx, hle⟩ := exists_notMem_null_le_integral hf (ae_iff.mp hp)
  exact ⟨x, not_not.mp hx, hle⟩

/-- Simultaneous selection on [t,t+1]. Here A is the squared gradient norm,
D is the dissipation per time and P can encode arbitrary a.e. identities.
The weighted sum dA + CD improves the paper's constant 3 to 2. If d = 0
we select directly from the a.e. zero set of D. -/
theorem goodTime {A D : ℝ → ℝ} {C t : ℝ} {P : ℝ → Prop}
    (hC : 0 < C) (hA : IntegrableOn A (Icc t (t+1)))
    (hD : IntegrableOn D (Icc t (t+1)))
    (hreg : ∀ᵐ s ∂volume.restrict (Icc t (t+1)), P s ∧ 0 ≤ A s ∧ 0 ≤ D s)
    (hbound : (∫ s in Icc t (t+1), A s) ≤ C) :
    ∃ s ∈ Icc t (t+1), P s ∧ A s ≤ 2*C ∧ 0 ≤ D s ∧
      D s ≤ 2 * ∫ z in Icc t (t+1), D z := by
  let μ : Measure ℝ := volume.restrict (Icc t (t+1))
  letI : IsProbabilityMeasure μ := ⟨by
    simp only [μ, Measure.restrict_apply_univ, Real.volume_Icc, add_sub_cancel_left,
      ENNReal.ofReal_one]⟩
  let d := ∫ z, D z ∂μ
  have ha : Integrable A μ := hA
  have hd : Integrable D μ := hD
  have hm : ∀ᵐ s ∂μ, s ∈ Icc t (t+1) := ae_restrict_mem measurableSet_Icc
  have hd0 : 0 ≤ᵐ[μ] D := hreg.mono fun _ h => h.2.2
  have hnn : 0 ≤ d := integral_nonneg_of_ae hd0
  rcases hnn.eq_or_lt with he | hp
  · have hzero := (integral_eq_zero_iff_of_nonneg_ae hd0 hd).mp he.symm
    obtain ⟨s, ⟨hs, ⟨hP, _, hDs⟩, hzero'⟩, hAs⟩ :=
      select_ae ha (hm.and (hreg.and hzero))
    refine ⟨s, hs, hP, hAs.trans (hbound.trans (by linarith)), hDs, ?_⟩
    change D s = 0 at hzero'
    change D s ≤ 2*d
    rw [hzero', ← he, mul_zero]
  · have hsum := (ha.const_mul d).add (hd.const_mul C)
    obtain ⟨s, ⟨hs, hP, hAs, hDs⟩, hle⟩ := select_ae hsum (hm.and hreg)
    simp only [Pi.add_apply] at hle
    rw [integral_add (ha.const_mul d) (hd.const_mul C), integral_const_mul,
        integral_const_mul] at hle
    change d * A s + C * D s ≤ d * (∫ z, A z ∂μ) + C * d at hle
    have h1 := mul_le_mul_of_nonneg_left hbound hp.le
    change d * (∫ z, A z ∂μ) ≤ d * C at h1
    refine ⟨s, hs, hP, ?_, hDs, ?_⟩
    · apply le_of_mul_le_mul_left _ hp
      linarith [mul_nonneg hC.le hDs]
    · change D s ≤ 2*d
      apply le_of_mul_le_mul_left _ hC
      linarith [mul_nonneg hp.le hAs]

/-- Monotonicity and a lower bound only on the physical time half-line
suffice for a finite energy limit and vanishing unit time drops. -/
theorem energy_drop {B : ℝ → ℝ} {b : ℝ} (hB : AntitoneOn B (Ici 0))
    (hbound : ∀ t, 0 ≤ t → b ≤ B t) :
    (∃ L : ℝ, Tendsto B atTop (𝓝 L)) ∧
    Tendsto (fun t => B t - B (t+1)) atTop (𝓝 0) := by
  let F : ℝ → ℝ := fun t => B (max t 0)
  have hanti : Antitone F := fun _ _ h =>
    hB (mem_Ici.mpr (le_max_right _ _)) (mem_Ici.mpr (le_max_right _ _))
      (max_le_max h le_rfl)
  have hbdd : BddBelow (range F) := by
    refine ⟨b, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hbound _ (le_max_right _ _)
  have heq : F =ᶠ[atTop] B :=
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht => congrArg B (max_eq_left ht)
  have hlim := (tendsto_atTop_ciInf hanti hbdd).congr' heq
  have hshift : Tendsto (fun t : ℝ => t + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_id
  exact ⟨⟨_, hlim⟩, by simpa only [sub_self] using hlim.sub (hlim.comp hshift)⟩

/-- Select good times tending to infinity with bounded squared gradients
and vanishing dissipation. The hypotheses are the energy dissipation
inequality, the uniform unit-window estimate and a.e. regularity. -/
theorem goodTime_selector {A D B : ℝ → ℝ} {C b : ℝ} {P : ℝ → Prop}
    (hC : 0 < C) (hB : AntitoneOn B (Ici 0)) (hb : ∀ t, 0 ≤ t → b ≤ B t)
    (hA : ∀ t, 0 ≤ t → IntegrableOn A (Icc t (t+1)))
    (hD : ∀ t, 0 ≤ t → IntegrableOn D (Icc t (t+1)))
    (hreg : ∀ᵐ s ∂volume, 0 ≤ s → P s ∧ 0 ≤ A s ∧ 0 ≤ D s)
    (hbound : ∀ t, 0 ≤ t → (∫ s in Icc t (t+1), A s) ≤ C)
    (hdrop : ∀ t, 0 ≤ t → (∫ s in Icc t (t+1), D s) ≤ B t - B (t+1)) :
    ∃ σ : ℝ → ℝ, Tendsto σ atTop atTop ∧ Tendsto (D ∘ σ) atTop (𝓝 0) ∧
      ∀ t, 0 ≤ t → σ t ∈ Icc t (t+1) ∧ P (σ t) ∧ A (σ t) ≤ 2*C := by
  have hsel (t : ℝ) : ∃ s, 0 ≤ t →
      s ∈ Icc t (t+1) ∧ P s ∧ A s ≤ 2*C ∧ 0 ≤ D s ∧ D s ≤ 2*(B t - B (t+1)) := by
    by_cases ht : 0 ≤ t
    · have hreg' : ∀ᵐ s ∂volume.restrict (Icc t (t+1)), P s ∧ 0 ≤ A s ∧ 0 ≤ D s := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hreg] with s hs h
        exact h (ht.trans hs.1)
      obtain ⟨s, hs, hP, ha, hd, he⟩ := goodTime hC (hA t ht) (hD t ht) hreg' (hbound t ht)
      exact ⟨s, fun _ => ⟨hs, hP, ha, hd, he.trans
        (mul_le_mul_of_nonneg_left (hdrop t ht) (by norm_num))⟩⟩
    · exact ⟨t, fun h => False.elim (ht h)⟩
  choose σ hσ using hsel
  have htop : Tendsto σ atTop atTop := tendsto_atTop_mono' atTop
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (hσ t ht).1.1) tendsto_id
  have hdecay : Tendsto (fun t => 2 * (B t - B (t+1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((energy_drop hB hb).2.const_mul 2)
  refine ⟨σ, htop, ?_, fun t ht =>
    ⟨(hσ t ht).1, (hσ t ht).2.1, (hσ t ht).2.2.1⟩⟩
  exact squeeze_zero' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (hσ t ht).2.2.2.1)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (hσ t ht).2.2.2.2) hdecay

/-- If an error is controlled in square by a vanishing scalar budget,
the error tends to zero. This applies to both the flux norm and the
distance in the weaker topology. -/
private theorem window_error {f g : ℝ → ℝ} {M : ℝ}
    (hfg : ∀ᶠ t in atTop, 0 ≤ f t ∧ f t ^ 2 ≤ M * g t)
    (hg : Tendsto g atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  have hsq : Tendsto (fun t => f t ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _)
      (hfg.mono fun _ h => h.2) ?_
    simpa only [mul_zero] using hg.const_mul M
  have hs := hsq.sqrt
  rw [Real.sqrt_zero] at hs
  exact hs.congr' (hfg.mono fun _ ht => Real.sqrt_sq ht.1)

/-- The input used in Section 8 up to the analytic compactness and flux
identification steps. In applications, A and J are the squared gradient
norm and the flux norm respectively, F is the free energy, D the
dissipation, and w embeds strong L² profiles into the dual of H¹.

The remaining PDE hypotheses are explicit. A bound on A puts a profile
in a fixed compact set K (Rellich). A limit of regular profiles with
vanishing J belongs to E (flux identification). At those limits,
convergence in the weaker metric together with convergence of the free
energy upgrades to strong convergence (uniform convexity and compactness
of the interaction). Only continuity of F on K is needed here. -/
theorem extracts_of_windows {Y : Type*} [MetricSpace Y]
    {A D J : ℝ → ℝ} {C b M : ℝ} {P : ℝ → Prop} {K : Set X}
    (F : X → ℝ) (w : X → Y) (hw : Continuous w)
    (hC : 0 < C) (hB : AntitoneOn (F ∘ u) (Ici 0))
    (hb : ∀ t, 0 ≤ t → b ≤ F (u t))
    (hA : ∀ t, 0 ≤ t → IntegrableOn A (Icc t (t+1)))
    (hD : ∀ t, 0 ≤ t → IntegrableOn D (Icc t (t+1)))
    (hreg : ∀ᵐ s ∂volume, 0 ≤ s → P s ∧ 0 ≤ A s ∧ 0 ≤ D s)
    (hbound : ∀ t, 0 ≤ t → (∫ s in Icc t (t+1), A s) ≤ C)
    (hdrop : ∀ t, 0 ≤ t → (∫ s in Icc t (t+1), D s) ≤ F (u t) - F (u (t+1)))
    (hJ : ∀ s, 0 ≤ s → P s → 0 ≤ J s ∧ J s ^ 2 ≤ M * D s)
    (hstep : ∀ t, 0 ≤ t → ∀ s ∈ Icc t (t+1),
      dist (w (u s)) (w (u t)) ^ 2 ≤ M * (F (u t) - F (u (t+1))))
    (hK : IsCompact K) (hF : ContinuousOn F K)
    (bounds : ∀ s, 0 ≤ s → P s → A s ≤ 2*C → u s ∈ K)
    (stationary : ∀ (s : ℕ → ℝ) (x : X), Tendsto s atTop atTop →
      (∀ᶠ j in atTop, P (s j) ∧ A (s j) ≤ 2*C) →
      Tendsto (u ∘ s) atTop (𝓝 x) → Tendsto (J ∘ s) atTop (𝓝 0) → x ∈ E)
    (strong : ∀ (t : ℕ → ℝ) (x : X), Tendsto t atTop atTop → x ∈ E →
      Tendsto (w ∘ u ∘ t) atTop (𝓝 (w x)) → Tendsto (F ∘ u ∘ t) atTop (𝓝 (F x)) →
      Tendsto (u ∘ t) atTop (𝓝 x)) :
    ExtractsInto u E := by
  obtain ⟨σ, htop, hd, hσ⟩ :=
    goodTime_selector hC hB hb hA hD hreg hbound hdrop
  have hmem : ∀ᶠ t in atTop, (u ∘ σ) t ∈ K := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    obtain ⟨hs, hp, ha⟩ := hσ t ht
    exact bounds _ (ht.trans hs.1) hp ha
  have hflux : Tendsto (J ∘ σ) atTop (𝓝 0) := by
    refine window_error (M := M) ?_ hd
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    obtain ⟨hs, hp, _⟩ := hσ t ht
    exact hJ _ (ht.trans hs.1) hp
  have hstat (t : ℕ → ℝ) (x : X) (ht : Tendsto t atTop atTop)
      (hx : Tendsto ((u ∘ σ) ∘ t) atTop (𝓝 x)) : x ∈ E := by
    refine stationary (σ ∘ t) x (htop.comp ht) ?_ hx (hflux.comp ht)
    exact ht.eventually ((eventually_ge_atTop (0 : ℝ)).mono fun s hs => (hσ s hs).2)
  obtain ⟨⟨L, hL⟩, hdec⟩ := energy_drop hB hb
  have hdist : Tendsto (fun t => dist (w (u (σ t))) (w (u t))) atTop (𝓝 0) := by
    refine window_error (M := M) ?_ hdec
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact ⟨dist_nonneg, hstep t ht _ (hσ t ht).1⟩
  refine of_goodTimes hK hmem hstat ?_
  intro t x ht hx
  have hxK := hK.isClosed.mem_of_tendsto hx (ht.eventually hmem)
  have he : F x = L := tendsto_nhds_unique
    ((hF x hxK).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hx, ht.eventually hmem⟩))
    (hL.comp (htop.comp ht))
  refine strong t x ht (hstat t x ht hx) ?_ ?_
  · exact ((hw.tendsto x).comp hx).congr_dist (hdist.comp ht)
  · rw [he]
    exact hL.comp ht

end Selection

section Transfer

open scoped InnerProductSpace

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MetricSpace Y]

/-- Passing from convergence in the dual of the test space to weak
convergence in L². Here S is a dense set of tests such as H¹ in L²,
and w is the embedding into the weaker metric space. -/
theorem weak_of_dense_tests {S : Set H} {w : H → Y} {n : ℕ → H} {x : H} {R : ℝ}
    (hS : Dense S)
    (htest : ∀ z ∈ S, ∃ b : ℝ, ∀ p q : H, ‖⟪p - q, z⟫_ℝ‖ ≤ b * dist (w p) (w q))
    (hbound : ∀ i, ‖n i‖ ≤ R)
    (hw : Tendsto (w ∘ n) atTop (𝓝 (w x))) :
    Strong.WeakTo n x := by
  intro y
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have he := half_pos hε
  have hR : 0 < R + ‖x‖ + 1 := by linarith [hbound 0, norm_nonneg (n 0), norm_nonneg x]
  obtain ⟨z, hz, hdist⟩ := hS.exists_dist_lt y (div_pos he hR)
  rw [dist_eq_norm, lt_div_iff₀ hR, mul_comm] at hdist
  obtain ⟨b, hb⟩ := htest z hz
  have htestlim : Tendsto (fun j => ⟪n j - x, z⟫_ℝ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => hb (n j) x) ?_
    simpa only [dist_self, mul_zero] using
      (hw.dist (tendsto_const_nhds (x := w x))).const_mul b
  filter_upwards [Metric.tendsto_nhds.mp htestlim _ he] with j hj
  rw [dist_zero_right] at hj
  have hest : ‖⟪n j - x, y - z⟫_ℝ‖ < ε / 2 := by
    refine (norm_inner_le_norm _ _).trans_lt (lt_of_le_of_lt ?_ hdist)
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
      (by linarith [hbound j])) (norm_nonneg _)
  rw [dist_eq_norm, ← inner_sub_left]
  calc
    ‖⟪n j - x, y⟫_ℝ‖ = ‖⟪n j - x, y - z⟫_ℝ + ⟪n j - x, z⟫_ℝ‖ := by
      rw [inner_sub_right, sub_add_cancel]
    _ ≤ ‖⟪n j - x, y - z⟫_ℝ‖ + ‖⟪n j - x, z⟫_ℝ‖ := norm_add_le _ _
    _ < ε := by linarith

/-- This discharges the last input `strong` of `extracts_of_windows`.
F is the free energy and I is the interaction integral, so F+I/2
is the integrated convex entropy. Sequential continuity of I under weak
convergence and the entropy tangent inequality remain explicit. -/
theorem transfer_of_entropy_tangent {S E : Set H} {w : H → Y}
    {u : ℝ → H} {F I : H → ℝ} {R : ℝ}
    (hS : Dense S)
    (htest : ∀ z ∈ S, ∃ b : ℝ, ∀ p q : H, ‖⟪p - q, z⟫_ℝ‖ ≤ b * dist (w p) (w q))
    (hbound : ∀ s, 0 ≤ s → ‖u s‖ ≤ R)
    (hI : ∀ n : ℕ → H, ∀ x : H, Strong.WeakTo n x → Tendsto (I ∘ n) atTop (𝓝 (I x)))
    (hconv : ∀ x ∈ E, ∃ c : ℝ, 0 < c ∧ ∃ a : H, ∀ s, 0 ≤ s →
      c * ‖u s - x‖ ^ 2 ≤ (F (u s) + I (u s) / 2) - (F x + I x / 2) - ⟪u s - x, a⟫_ℝ)
    (t : ℕ → ℝ) (x : H) (ht : Tendsto t atTop atTop) (hx : x ∈ E)
    (hw : Tendsto (w ∘ u ∘ t) atTop (𝓝 (w x)))
    (hf : Tendsto (F ∘ u ∘ t) atTop (𝓝 (F x))) :
    Tendsto (u ∘ t) atTop (𝓝 x) := by
  let v : ℕ → H := fun j => u (max (t j) 0)
  have heq : u ∘ t =ᶠ[atTop] v := (ht.eventually (eventually_ge_atTop (0 : ℝ))).mono
    fun j hj => congrArg u (max_eq_left hj).symm
  have hw' : Tendsto (w ∘ v) atTop (𝓝 (w x)) := hw.congr' (heq.fun_comp w)
  have hf' : Tendsto (F ∘ v) atTop (𝓝 (F x)) := hf.congr' (heq.fun_comp F)
  have hweak : Strong.WeakTo v x := weak_of_dense_tests hS htest
    (fun j => hbound _ (le_max_right _ _)) hw'
  obtain ⟨c, hc, a, hcx⟩ := hconv x hx
  have hstrong : Tendsto v atTop (𝓝 x) := Strong.strong_of_entropy
    (F := fun y => F y + I y / 2) (a := a) hc hweak
    (fun j => hcx _ (le_max_right _ _)) (hf'.add ((hI v x hweak).div_const 2))
  exact hstrong.congr' heq.symm

end Transfer

end MichieKing.Omega
