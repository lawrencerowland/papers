import Missing.Minimal

/-! Any actual survey decreases strictly between the two extreme heights.
The comparison hill has no atoms, so it can furnish the desired quantiles. -/
noncomputable section
open Filter MeasureTheory Set Topology Real Paired
open scoped ContDiff
namespace Missing
open Paired.Sard Paired.Layout Metric
namespace Survey
variable {x y z m t a b : ℝ} {p : Plane}

variable {f g : Plane → ℝ}

theorem area (hg : Admissible g) (z : ℝ) :
    aboveArea g z = ground.real (g ⁻¹' Ioi z) := by
  rw [aboveArea,Measure.real_def,Measure.real_def,
    Measure.map_apply hg.smooth.continuous.measurable measurableSet_Ioi]

theorem at_bottom (hg : Admissible g) (hz : z ≤ 0) :
    aboveArea g z = ground.real univ := by
  rw [area hg]
  apply measureReal_congr
  filter_upwards [Single.almost_inner] with p hp
  exact propext (iff_of_true (hz.trans_lt (hg.pos p hp.1)) (mem_univ p))

theorem at_top (hg : Admissible g) (hz : 800 ≤ z) : aboveArea g z = 0 := by
  rw [area hg,← measureReal_empty (μ := ground)]
  apply measureReal_congr
  filter_upwards [Single.almost_inner] with p hp
  exact propext (iff_of_false ((hg.ceiling p (inner_sub hp.1)).1.trans hz).not_gt
    (notMem_empty p))

theorem strict (hg : Admissible g) : StrictAntiOn (aboveArea g) (Icc (0:ℝ) 800) := by
  letI := ground_finite
  intro x hx y hy hxy
  obtain ⟨z,hxz,hzy⟩ := exists_between hxy
  have h₀ := hx.1.trans_lt hxz
  have h₁ := hzy.trans_le hy.2
  have hr := hg.rim (2,2) (by norm_num [frame,Prod.le_def]) (by norm_num [Sard.inner])
  have hc : Continuous (fun w => g (w,w)) :=
    hg.smooth.continuous.comp (continuous_id.prodMk continuous_id)
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc' (by norm_num : (1:ℝ) ≤ 2)
    hc.continuousOn (show z ∈ Icc (g (2,2)) (g (1,1)) by rw [hr,hg.right];exact ⟨h₀.le,h₁.le⟩)
  change g (w,w) = z at he
  have hp : (w,w) ∈ frame :=
    ⟨⟨by linarith [hw.1],by linarith [hw.1]⟩,hw.2,hw.2⟩
  have hi : (w,w) ∈ Sard.inner := by_contra (fun hn =>
    h₀.ne' (he.symm.trans (hg.rim _ hp hn)))
  have hpos := Single.open_mass (isOpen_Ioo.preimage hg.smooth.continuous) hi
    (show g (w,w) ∈ Ioo x y by rw [he];exact ⟨hxz,hzy⟩)
  have hsub : g ⁻¹' Ioo x y ⊆ (g ⁻¹' Ioi x) \ (g ⁻¹' Ioi y) :=
    fun _ h => ⟨h.1,h.2.not_gt⟩
  have hs := hpos.trans_le (measureReal_mono hsub (measure_ne_top ground _))
  rw [measureReal_diff (preimage_mono (Ioi_subset_Ioi hxy.le))
    (hg.smooth.continuous.measurable measurableSet_Ioi),sub_pos] at hs
  rwa [area hg,area hg]

/-- The height X(y) in the model hill having the prescribed area above y. -/
theorem quantiles (hg : Admissible g) (hm : m ∈ Ioo (0:ℝ) 800) :
    ∃ (t : ℝ) (X : ℝ → ℝ), StrictMonoOn X (Icc (0:ℝ) 800) ∧ X 0 = 0 ∧
      X m = m ∧ X 800 = 800 ∧ ∀ z ∈ Icc (0:ℝ) 800,
        X z ∈ Icc (0:ℝ) 800 ∧ aboveArea (Single.hill m t) (X z) = aboveArea g z := by
  obtain ⟨u,hu⟩ := Single.match_centre hg hm
  let f := Single.hill m u
  have hf : Admissible f := Single.admissible hm u
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 800 := by norm_num
  have h8 : (800:ℝ) ∈ Icc (0:ℝ) 800 := by norm_num
  have hm' : m ∈ Icc (0:ℝ) 800 := ⟨hm.1.le,hm.2.le⟩
  have cont : ContinuousOn (aboveArea f) (Icc (0:ℝ) 800) := by
    rw [show aboveArea f = Single.reading m u from funext fun z => (Single.read_eq m u z).symm]
    exact fun z _ => (Single.level_continuous hm u z).continuousWithinAt
  have hq (z : ℝ) : ∃ w ∈ Icc (0:ℝ) 800, z ∈ Icc (0:ℝ) 800 → aboveArea f w = aboveArea g z := by
    by_cases hz : z ∈ Icc (0:ℝ) 800
    · have hsub : aboveArea g z ∈ Icc (aboveArea f 800) (aboveArea f 0) := by
        rw [(at_bottom hf (le_refl (0:ℝ))).trans (at_bottom hg le_rfl).symm,
          (at_top hf (le_refl (800:ℝ))).trans (at_top hg le_rfl).symm]
        exact ⟨(strict hg).antitoneOn hz h8 hz.2,(strict hg).antitoneOn h0 hz hz.1⟩
      obtain ⟨w,hw,he⟩ := intermediate_value_Icc' h0.2 cont hsub
      exact ⟨w,hw,fun _ => he⟩
    exact ⟨0,h0,fun h => (hz h).elim⟩
  choose X hX hE using hq
  refine ⟨u,X,?_,?_,?_,?_,fun z hz => ⟨hX _,hE z hz⟩⟩
  · intro x hx y hy hxy
    apply ((strict hf).lt_iff_gt (hX y) (hX x)).mp
    rw [hE _ hy,hE _ hx]
    exact strict hg hx hy hxy
  · apply (strict hf).injOn (hX 0) h0
    rw [hE _ h0,at_bottom hf le_rfl,at_bottom hg le_rfl]
  · apply (strict hf).injOn (hX m) hm'
    rw [hE _ hm']
    exact hu.symm.trans (Single.read_eq m u m)
  · apply (strict hf).injOn (hX 800) h8
    rw [hE _ h8,at_top hf le_rfl,at_top hg le_rfl]

end Survey
end Missing
