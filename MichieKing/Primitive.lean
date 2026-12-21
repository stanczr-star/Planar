import MichieKing.SecondEntropy

/-!
# Curvature of the second entropy

We recover the oriented primitive from the bounded-interval Taylor kernel.
The fundamental theorem of calculus applies away from vacuum. At the reference
density 1 the two orientations agree, so no separate derivative is assumed.
-/

noncomputable section
namespace MichieKing.Second

open Set Real Filter MeasureTheory
open scoped Topology

variable {a θ ε s K : ℝ}

/-- The Taylor kernel has an exact oriented-interval representation even at zero.
This identity does not require separate integrability of 1/D at zero. -/
theorem entropy_oriented (L : Law) (a θ ε : ℝ) (hK : 1 ≤ K) (hs : s ∈ Icc 0 K) :
    entropy L a θ K ε s = ∫ z in (1 : ℝ)..s, (s - z) / L.D a θ ε z := by
  rcases le_total s 1 with h | h
  · have eq : kernel L a θ ε s =
        (Ioc s 1).indicator (fun z => -((s - z) / L.D a θ ε z)) := by
      ext z
      by_cases hz : z ≤ 1
      · by_cases ht : s < z
        · rw [indicator_of_mem (show z ∈ Ioc s 1 from ⟨ht,hz⟩)]
          simp only [kernel, weight, if_pos hz, max_eq_left (sub_nonneg.mpr ht.le)]
          ring
        · have nh : z ∉ Ioc s 1 := fun hm => ht hm.1
          simp only [indicator_of_notMem nh, kernel, weight, if_pos hz,
            max_eq_right (sub_nonpos.mpr (le_of_not_gt ht)), zero_div]
      · have nh : z ∉ Ioc s 1 := fun hm => hz hm.2
        simp only [indicator_of_notMem nh, kernel, weight, if_neg hz,
          max_eq_right (sub_nonpos.mpr (h.trans (le_of_not_ge hz))), zero_div]
    rw [entropy, eq, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc hs.1 hK), intervalIntegral.integral_of_ge h,
      integral_neg]
  · have eq : kernel L a θ ε s =
        (Ioc 1 s).indicator (fun z => (s - z) / L.D a θ ε z) := by
      ext z
      by_cases hz : z ≤ 1
      · have nh : z ∉ Ioc 1 s := fun hm => hm.1.not_ge hz
        simp only [indicator_of_notMem nh, kernel, weight, if_pos hz,
          max_eq_right (sub_nonpos.mpr (hz.trans h)), zero_div]
      · by_cases ht : z ≤ s
        · rw [indicator_of_mem (show z ∈ Ioc 1 s from ⟨lt_of_not_ge hz,ht⟩)]
          simp only [kernel, weight, if_neg hz, max_eq_left (sub_nonneg.mpr ht)]
        · have nh : z ∉ Ioc 1 s := fun hm => ht hm.2
          simp only [indicator_of_notMem nh, kernel, weight, if_neg hz,
            max_eq_right (sub_nonpos.mpr (le_of_not_ge ht)), zero_div]
    rw [entropy, eq, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc zero_le_one hs.2), intervalIntegral.integral_of_le h]

theorem reciprocal_continuous (L : Law) (ha : 0 < a) (hθ : 0 < θ) (he : 0 ≤ ε) :
    ContinuousOn (fun z => 1 / L.D a θ ε z) (Ioi 0) := by
  have hr := ((r_continuous ha hθ).mono Ioi_subset_Ici_self).add (continuousOn_const (c := ε))
  have hd : ContinuousOn (L.D a θ ε) (Ioi 0) := by
    cases L
    · exact (continuousOn_const.mul hr).mul continuousOn_const
    · exact (continuousOn_const.mul hr).mul hr
  exact continuousOn_const.div hd (fun _ hz => (posD L ha hθ he hz).ne')

private theorem interval_from_one {f : ℝ → ℝ} (hc : ContinuousOn f (Ioi 0)) (hs : 0 < s) :
    IntervalIntegrable f volume 1 s := by
  apply ContinuousOn.intervalIntegrable
  apply hc.mono
  intro t ht
  exact lt_of_lt_of_le (lt_min zero_lt_one hs) ht.1

private theorem from_one_deriv {f : ℝ → ℝ} (hc : ContinuousOn f (Ioi 0)) (hs : 0 < s) :
    HasDerivAt (fun t => ∫ z in (1 : ℝ)..t, f z) (f s) s :=
  intervalIntegral.integral_hasDerivAt_right (interval_from_one hc hs)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hc s hs)
    (hc.continuousAt (Ioi_mem_nhds hs))

theorem entropy_split (L : Law) (ha : 0 < a) (hθ : 0 < θ) (he : 0 ≤ ε)
    (hK : 1 ≤ K) (hs : s ∈ Ioc 0 K) :
    entropy L a θ K ε s =
      s * (∫ z in (1 : ℝ)..s, 1 / L.D a θ ε z) -
        (∫ z in (1 : ℝ)..s, z * (1 / L.D a θ ε z)) := by
  have hc := reciprocal_continuous L ha hθ he
  have h1 := interval_from_one (continuousOn_const (c := s) |>.mul hc) hs.1
  have h2 := interval_from_one (continuousOn_id.mul hc) hs.1
  simp only [id_eq] at h2
  rw [entropy_oriented L a θ ε hK ⟨hs.1.le, hs.2⟩,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub h1 h2]
  apply intervalIntegral.integral_congr
  intro t _
  ring

/-- Derivative of the actual integral used in the compactness argument. -/
theorem entropy_deriv (L : Law) (ha : 0 < a) (hθ : 0 < θ) (he : 0 ≤ ε)
    (hK : 1 ≤ K) (hs : s ∈ Ioo 0 K) :
    HasDerivAt (entropy L a θ K ε) (∫ z in (1 : ℝ)..s, 1 / L.D a θ ε z) s := by
  have hc := reciprocal_continuous L ha hθ he
  have hd := ((hasDerivAt_id' s).fun_mul (from_one_deriv hc hs.1)).fun_sub
    (from_one_deriv (continuousOn_id.mul hc) hs.1)
  simp only [one_mul, id_eq, add_sub_cancel_right] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
  exact entropy_split L ha hθ he hK ⟨ht.1, ht.2.le⟩

/-- Equation (5.1) for both laws, with ε = 0 included. -/
theorem entropy_second (L : Law) (ha : 0 < a) (hθ : 0 < θ) (he : 0 ≤ ε)
    (hK : 1 ≤ K) (hs : s ∈ Ioo 0 K) :
    HasDerivAt (deriv (entropy L a θ K ε)) (1 / L.D a θ ε s) s := by
  apply (from_one_deriv (reciprocal_continuous L ha hθ he) hs.1).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
  exact (entropy_deriv L ha hθ he hK ht).deriv

theorem entropy_deriv_one (L : Law) (ha : 0 < a) (hθ : 0 < θ) (he : 0 ≤ ε)
    (hK : 1 < K) : HasDerivAt (entropy L a θ K ε) 0 1 := by
  simpa using entropy_deriv L ha hθ he hK.le (show (1 : ℝ) ∈ Ioo 0 K from ⟨zero_lt_one,hK⟩)

end MichieKing.Second
