import Paired.SmoothStep

/-! Smooth, strictly increasing interpolation through a finite ordered
set of prescribed points. Each adjoining segment is flat at both ends. -/
noncomputable section
open Filter MeasureTheory Set Topology Real Paired
open scoped ContDiff
namespace Missing
open Paired.Sard Metric
namespace Survey
variable {x y z m t a b : ℝ} {p : Plane}

private theorem step_strict : StrictMonoOn smoothTransition (Icc (0:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) smoothTransition.continuous.continuousOn
  rw [interior_Icc]
  exact fun _ h => step_speed h

private theorem one_interval (h : a < b) (h' : x < y) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ StrictMonoOn F (Icc x y) ∧
      (∀ w, w ≤ x → F w = a) ∧ (∀ w, y ≤ w → F w = b) := by
  let U := fun w => (w-x)/(y-x)
  have hr (w : ℝ) (hw : w ∈ Icc x y) : U w ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hw.1) (sub_nonneg.mpr h'.le),
      (div_le_one (sub_pos.mpr h')).mpr (sub_le_sub_right hw.2 _)⟩
  have ht : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  refine ⟨fun w => a + (b-a)*smoothTransition (U w),?_,?_,?_,?_⟩
  · unfold U
    fun_prop
  · intro s hs t ht' hst
    apply add_lt_add_left
    apply mul_lt_mul_of_pos_left _ (sub_pos.mpr h)
    exact step_strict (hr _ hs) (hr _ ht')
      (div_lt_div_of_pos_right (sub_lt_sub_right hst _) (sub_pos.mpr h'))
  · intro w hw
    dsimp only
    rw [smoothTransition.zero_of_nonpos (show U w ≤ 0 from div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hw) (sub_nonneg.mpr h'.le)),mul_zero,add_zero]
  intro w hw
  dsimp only
  rw [smoothTransition.one_of_one_le (show 1 ≤ U w from
    (one_le_div (sub_pos.mpr h')).mpr (sub_le_sub_right hw _)),mul_one]
  ring

theorem interpolate {X : ℝ → ℝ} (hX : StrictMonoOn X (Icc (0:ℝ) 800))
    (S : Finset ℝ) (ha : a ∈ Icc (0:ℝ) 800) (hb : b ∈ Icc (0:ℝ) 800)
    (hab : a < b) (hS : ∀ z ∈ S, z ∈ Ioo a b) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ StrictMonoOn F (Icc (X a) (X b)) ∧
      (∀ w, w ≤ X a → F w = a) ∧ (∀ w, X b ≤ w → F w = b) ∧
      ∀ z ∈ S, F (X z) = z := by
  induction S using Finset.strongInductionOn generalizing a b with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨z,hz⟩ := h
      have hz' := hS z hz
      have hz'' : z ∈ Icc (0:ℝ) 800 := ⟨ha.1.trans hz'.1.le,hz'.2.le.trans hb.2⟩
      have h₀ := hX ha hz'' hz'.1
      have h₁ := hX hz'' hb hz'.2
      obtain ⟨F,hF,hFm,hFa,hFz,hF'⟩ := ih (S.filter (· < z))
        (Finset.filter_ssubset.mpr ⟨z,hz,lt_irrefl _⟩) ha hz'' hz'.1 (by
          intro q hq
          obtain ⟨hq',hq''⟩ := Finset.mem_filter.mp hq
          exact ⟨(hS q hq').1,hq''⟩)
      obtain ⟨G,hG,hGm,hGz,hGb,hG'⟩ := ih (S.filter (z < ·))
        (Finset.filter_ssubset.mpr ⟨z,hz,lt_irrefl _⟩) hz'' hb hz'.2 (by
          intro q hq
          obtain ⟨hq',hq''⟩ := Finset.mem_filter.mp hq
          exact ⟨hq'',(hS q hq').2⟩)
      let T := fun u => F u + G u - z
      have hL (u : ℝ) (hu : u ≤ X z) : T u = F u := by simp [T,hGz u hu]
      have hR (u : ℝ) (hu : X z ≤ u) : T u = G u := by
        unfold T
        rw [hFz u hu]
        ring
      refine ⟨T,(hF.add hG).sub contDiff_const,?_,
        fun w hw => (hL _ (hw.trans h₀.le)).trans (hFa w hw),
        fun w hw => (hR _ (h₁.le.trans hw)).trans (hGb w hw),?_⟩
      · intro u hu v hv huv
        rcases le_or_gt v (X z) with hv'|hv'
        · have hu' := huv.le.trans hv'
          rw [hL u hu',hL v hv']
          exact hFm ⟨hu.1,hu'⟩ ⟨hu.1.trans huv.le,hv'⟩ huv
        rw [hR v hv'.le]
        rcases le_or_gt (X z) u with hu'|hu'
        · rw [hR u hu']
          exact hGm ⟨hu',hu.2⟩ ⟨hv'.le,hv.2⟩ huv
        rw [hL u hu'.le]
        have ha' := hFm ⟨hu.1,hu'.le⟩ ⟨h₀.le,le_rfl⟩ hu'
        have hb' := hGm ⟨le_rfl,h₁.le⟩ ⟨hv'.le,hv.2⟩ hv'
        rw [hFz _ le_rfl] at ha'
        rw [hGz _ le_rfl] at hb'
        exact ha'.trans hb'
      intro q hq
      have hi := hS q hq
      have hq' : q ∈ Icc (0:ℝ) 800 := ⟨ha.1.trans hi.1.le,hi.2.le.trans hb.2⟩
      rcases lt_trichotomy q z with h|h|h
      · exact (hL _ (hX hq' hz'' h).le).trans (hF' _ (Finset.mem_filter.mpr ⟨hq,h⟩))
      · subst q
        exact (hL _ le_rfl).trans (hFz _ le_rfl)
      exact (hR _ (hX hz'' hq' h).le).trans (hG' _ (Finset.mem_filter.mpr ⟨hq,h⟩))
    obtain ⟨F,hF,hFm,hFa,hFb⟩ := one_interval hab (hX ha hb hab)
    exact ⟨F,hF,hFm,hFa,hFb,fun z hz => (h ⟨z,hz⟩).elim⟩

end Survey
end Missing
