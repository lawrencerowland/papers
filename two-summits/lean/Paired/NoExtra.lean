import Paired.Realise
/-! The reference terrain has no extraneous critical height below its peaks.
This is the step that turns a list of examples into an exact inverse result. -/
noncomputable section
open Set Filter Topology Real MeasureTheory TwoSummits
namespace Paired

theorem deriv_equal {f g : ℝ → ℝ} {a b y : ℝ} (he : EqOn f g (Icc a b))
    (hy : y ∈ Ioo a b) : deriv f y = deriv g y :=
  (he.eventuallyEq.filter_mono (le_principal_iff.mpr (Icc_mem_nhds hy.1 hy.2))).deriv_eq

theorem segment_speed {f : ℝ → ℝ} {a b u v y : ℝ} (he : EqOn (segment a b u v) f (Icc a b))
    (hne : u ≠ v) (hy : y ∈ Ioo a b) : deriv f y ≠ 0 := by
  have hd := sub_pos.mpr (hy.1.trans hy.2)
  have hi : (y-a)/(b-a) ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr hy.1) hd,(div_lt_one hd).mpr (by linarith [hy.2])⟩
  obtain ⟨p,hp,h⟩ := step_deriv_pos hi
  have hh := ((h.comp y (((hasDerivAt_id' y).sub_const a).div_const (b-a))).const_mul
    (v-u)).const_add u
  rw [← deriv_equal he hy]
  exact hh.deriv.symm ▸ (mul_ne_zero (sub_ne_zero.mpr hne.symm)
    (mul_ne_zero hp.ne' (div_ne_zero one_ne_zero hd.ne')))

namespace Layout
open Sard
variable {S : Set ℝ} (B : Layout S) (s : S) {y : ℝ}

theorem H_moving {a b p : ℝ} {f : ℝ → ℝ}
    (he : EqOn (fun x => B.H (f x)) (B.R s) (Icc a b)) (hy : y ∈ Ioo a b)
    (hi : f y ∈ Icc 0 B.L) (hd : HasDerivAt f p y) (hp : p ≠ 0) (hn : B.R s y ∉ S) :
    deriv (B.R s) y ≠ 0 := by
  have hh : B.H (f y) ∉ S := fun h => hn ((show B.H (f y) = B.R s y from he (Ioo_subset_Icc_self hy)) ▸ h)
  have hm := (B.H_smooth.differentiable (by simp) (f y)).hasDerivAt.comp y hd
  rw [← deriv_equal he hy]
  exact mt (fun ht => hm.deriv.symm.trans ht) (mul_ne_zero (B.H_speed hi hh).ne' hp)

theorem critical (hi : y ∈ Ioo (-2:ℝ) 2) (hd : deriv (B.R s) y = 0)
    (hh : B.R s y < 800) : B.R s y ∈ S := by
  by_contra hn
  rcases lt_trichotomy y (-1) with h|h|h
  · exact segment_speed (B.part_near s) (by norm_num) ⟨hi.1,h⟩ hd
  · rw [h,end_at (B.part_near s) (by norm_num)] at hh
    exact lt_irrefl _ hh
  rcases lt_trichotomy y B.a with ha|ha|ha
  · exact segment_speed (B.part_slope s) B.hM.ne' ⟨h,ha⟩ hd
  · rw [ha,end_at (B.part_slope s) B.start] at hn
    exact hn B.top.1
  rcases lt_trichotomy y (B.b s) with hb|hb|hb
  · exact B.H_moving s (f := fun x => B.L+B.a-x) (B.part_down s) ⟨ha,hb⟩
      (B.down_in s ⟨ha.le,hb.le⟩) ((hasDerivAt_id' y).const_sub _) (by norm_num) hn hd
  · rw [hb,B.level] at hn
    exact hn s.property
  rcases lt_trichotomy y (B.l s) with hl|hl|hl
  · exact B.H_moving s (f := fun x => B.t s+x-B.b s) (B.part_up s) ⟨hb,hl⟩
      (B.up_in s ⟨hb.le,hl.le⟩) (((hasDerivAt_id' y).const_add _).sub_const _)
      (by norm_num) hn hd
  · rw [hl,← B.part_far s (left_mem_Icc.mpr (B.lr s).le),
      l,Slide.before _ (B.good s) (le_refl _)] at hn
    exact hn B.top.1
  rcases lt_trichotomy y (B.r s) with hr|hr|hr
  · rw [← deriv_equal (B.part_far s) ⟨hl,hr⟩] at hd
    exact Slide.summit_speed (B.good s) B.hM ⟨hl,hr⟩
      (fun he => hh.ne (he.symm ▸ B.top_level s)) hd
  · rw [hr,← B.part_far s (right_mem_Icc.mpr (B.lr s).le),
      r,Slide.after _ (B.good s) (le_refl _)] at hn
    exact hn B.top.1
  rcases lt_trichotomy y (B.e s) with he|he|he
  · exact B.H_moving s (f := fun x => B.L+B.r s-x) (B.part_rear s) ⟨hr,he⟩
      (B.rear_in s ⟨hr.le,he.le⟩) ((hasDerivAt_id' y).const_sub _) (by norm_num) hn hd
  · have hu : B.R s (B.e s) = s.val := by
      rw [← B.part_slow s (left_mem_Icc.mpr (B.ed s))]
      change B.H ((B.d-B.e s)/3) = _
      rw [show (B.d-B.e s)/3 = B.t s by unfold e; ring,B.H_at]
    rw [he,hu] at hn
    exact hn s.property
  rcases lt_trichotomy y B.d with hh|hh|hh
  · exact B.H_moving s (f := fun x => (B.d-x)/3) (B.part_slow s) ⟨he,hh⟩
      (B.slow_in s ⟨he.le,hh.le⟩) (((hasDerivAt_id' y).const_sub _).div_const 3)
      (by norm_num) hn hd
  · rw [hh,start_at (B.part_tail s) B.last] at hn
    exact hn B.bottom.1
  exact segment_speed (B.part_tail s) B.hm.ne' ⟨hh,hi.2⟩ hd

theorem exclude : choices (Measure.map (B.terrain s) ground) ⊆ S := by
  intro x hx
  have hx' := (choices_inside _ hx).2
  obtain ⟨⟨u,v⟩,hi,he,hg⟩ := reference_critical (B.admissible s) hx
  obtain ⟨ha,hb⟩ := (B.crest s).critical_row hi hg
  have he' : B.R s v = x := ha.symm.trans he
  exact he' ▸ B.critical s hi.2 hb (he'.trans_lt hx')

end Layout
end Paired
