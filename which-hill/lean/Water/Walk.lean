import Water.DiscWalk
import Water.Band

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal
namespace Water.Down
open MountainPasses

open Paired Paired.Sard TwoSummits
open scoped ContDiff NNReal

/-! No terrain is built in here. Use the unmodified definitions Walk,
Within, Admissible and bestPass from TwoSummits and Paired. -/

abbrev chart := Complex.equivRealProdCLM
def room : Set ℂ := chart ⁻¹' Sard.inner
def tile : Set ℂ := chart ⁻¹' frame
def A := chart.symm (-1,-1)
def B := chart.symm (1,1)

variable {g : Plane → ℝ} {z : ℂ} {d L : ℝ}

theorem room_in : room ⊆ tile := fun _ h => inner_sub h
theorem tile_compact : IsCompact tile :=
  chart.toHomeomorph.isCompact_preimage.mpr frame_compact
theorem tile_convex : Convex ℝ tile :=
  frame_convex.linear_preimage chart.toLinearEquiv.toLinearMap
theorem room_convex : Convex ℝ room :=
  ((convex_Ioo (-2:ℝ) 2).prod (convex_Ioo (-2:ℝ) 2)).linear_preimage
    chart.toLinearEquiv.toLinearMap

theorem square_control (hg : Admissible g) : Controlled room (g ∘ chart) id := by
  have h : ContDiff ℝ ∞ (g ∘ chart) := hg.smooth.comp chart.contDiff
  refine ⟨⟨inner_open.preimage chart.continuous,room_convex,(h.of_le (by simp)).contDiffOn⟩,
    fun _ ha => core_compact tile_compact room_in h.continuous.continuousOn
      (fun _ hz hn => (hg.rim _ hz hn).le) ha,?_⟩
  have hh : ContDiff ℝ ∞ (fderiv ℝ (g ∘ chart)) := h.fderiv_right (by simp)
  have hc : Continuous (fderiv ℝ (fderiv ℝ (g ∘ chart))) :=
    (hh.fderiv_right (m := ∞) (by simp)).continuous
  obtain ⟨C,hC⟩ := tile_compact.exists_bound_of_continuousOn
    (f := fderiv ℝ (fderiv ℝ (g ∘ chart))) hc.continuousOn
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro x hx y hy _
  rw [id,dist_eq_norm]
  exact tile_convex.norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => hh.differentiable (by simp) w)
    (fun w hw => (hC w hw).trans (le_max_right _ _)) (room_in hy) (room_in hx)

theorem square_peaks (hg : Admissible g) (hz : z ∈ room) (h : IsLocalMax (g ∘ chart) z) :
    z = A ∨ z = B := by
  have hm : IsLocalMaxOn g frame (chart z) := by
    have ht : Tendsto chart.symm (𝓝[frame] (chart z)) (𝓝 z) := by
      simpa using (chart.symm.continuous.continuousWithinAt
        (x := chart z) (s := frame)).tendsto
    have hp : ∀ᶠ x in 𝓝 z, g (chart x) ≤ g (chart z) := h
    simpa using ht.eventually hp
  rcases (hg.maxima _ (room_in hz)).mp hm with h|h
  · exact Or.inl (chart.injective (by rw [A,chart.apply_symm_apply,h]))
  exact Or.inr (chart.injective (by rw [B,chart.apply_symm_apply,h]))


theorem square_lower (hg : Admissible g) {X Y : ℝ → ℝ} (h : Walk X Y)
    (hb : Within (fun t => g (X t,Y t)) d) : 800 - bestPass g ≤ d := by
  have hf : (800-d) ∈ floors g := by
    refine ⟨X,Y,h,fun t ht => ?_⟩
    have hw := includes_drop hb ht
    rw [h.2.2.1,h.2.2.2.1,hg.left] at hw
    linarith
  have hh : 800-d ≤ bestPass g := le_csSup (floors_bdd g) hf
  linarith

theorem square_upper (hg : Admissible g) (hL : 800 - bestPass g < L) :
    ∃ d < L, Nonempty (Trail room (g ∘ chart) A B d) := by
  obtain ⟨a,⟨X,Y,hw,ha⟩,hlt⟩ := exists_lt_of_lt_csSup (floors_nonempty hg)
    (show max 0 (800-L) < bestPass g from max_lt (pass_inside hg).1 (by linarith))
  have h0 : 0 < a := lt_of_le_of_lt (le_max_left _ _) hlt
  let γ := fun t => chart.symm (X t,Y t)
  have hc : ContinuousOn γ times :=
    chart.symm.continuous.comp_continuousOn (hw.1.prodMk hw.2.1)
  have hA : A ∈ γ '' times :=
    ⟨-1,by norm_num [times],by simp [γ,A,hw.2.2.1,hw.2.2.2.1]⟩
  have hB : B ∈ γ '' times :=
    ⟨1,by norm_num [times],by simp [γ,B,hw.2.2.2.2.1,hw.2.2.2.2.2.1]⟩
  have hi : γ '' times ⊆ room := by
    rintro _ ⟨t,ht,rfl⟩
    simp only [room,mem_preimage,γ,chart.apply_symm_apply]
    by_contra hn
    exact (h0.trans_le (ha t ht)).ne (hg.rim _ (walk_in hw ht) hn).symm
  have ht : ∀ z ∈ γ '' times, a ≤ (g ∘ chart) z := by
    rintro _ ⟨t,h,rfl⟩
    simpa only [Function.comp_apply,γ,chart.apply_symm_apply] using ha t h
  refine escape (square_control hg) id_modulus osgood_id (fun _ => square_peaks hg)
    (isPreconnected_Icc.image γ hc) hA hB hi h0 ht ?_
  rw [Function.comp_apply,A,chart.apply_symm_apply,hg.left]
  linarith [le_max_right 0 (800-L)]


/-- Every strict budget can be met with finite speed, in the interior. -/
theorem almost (hg : Admissible g) (hL : 800 - bestPass g < L) :
    ∃ d < L, ∃ X Y, Walk X Y ∧ Within (fun t => g (X t,Y t)) d ∧
      (∃ K : ℝ≥0, LipschitzOnWith K (fun t => (X t,Y t)) times) ∧
        ∀ t ∈ times, (X t,Y t) ∈ Sard.inner := by
  obtain ⟨d,hd,⟨T⟩⟩ := square_upper hg hL
  let p := chart ∘ T.itinerary
  obtain ⟨K,hK⟩ := T.finite_speed
  have hl : LipschitzOnWith _ p times := chart.lipschitz.lipschitzOnWith.comp hK
    (mapsTo_univ _ _)
  have hi : ∀ t ∈ times, p t ∈ Sard.inner := fun _ ht => T.travel ht
  refine ⟨d,hd,fun t => (p t).1,fun t => (p t).2,?_,T.within,⟨_,hl⟩,hi⟩
  refine ⟨hl.continuousOn.fst,hl.continuousOn.snd,?_,?_,?_,?_,fun t ht => ?_⟩
  · simp [p,A]
  · simp [p,A]
  · simp [p,B]
  · simp [p,B]
  have hh := inner_sub (hi t ht)
  rw [← square_eq] at hh
  exact hh

/-- The infimum runs over all continuous walks on the closed square.
This statement does not entail that an optimal walk exists. -/
theorem total_descent (hg : Admissible g) :
    sInf {d | ∃ X Y, Walk X Y ∧ Within (fun t => g (X t,Y t)) d} = 800 - bestPass g := by
  refine cut ?_ ?_
  · rintro d ⟨X,Y,h,h'⟩
    exact square_lower hg h h'
  intro L hL
  obtain ⟨d,hd,X,Y,hw,hb,_⟩ := almost hg hL
  exact ⟨d,hd,X,Y,hw,hb⟩

end Water.Down
