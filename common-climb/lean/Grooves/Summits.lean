import Grooves.AxisMax
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

namespace Dome
variable {s : Spec} (D : Dome s) {x y u v i : ℝ} {p q : Plane}

theorem side_zero (hi : |i| = 1) (h : (x,y) ∉ Sard.inner) :
    D.side i (x,y) = 0 := by
  have he : 2 ≤ |x| ∨ 2 ≤ |y| := by
    by_contra! hn
    exact h ⟨abs_lt.mp hn.1,abs_lt.mp hn.2⟩
  have hh : 1 ≤ distW (x,y) := by
    have h₁ (z : ℝ) (hz : 2 ≤ |z|) : 1 ≤ |z+1| := by
      have hh : |z| ≤ |z+1|+1 := by simpa using abs_sub (z+1) (1:ℝ)
      linarith
    rcases he with hx|hy
    · exact (h₁ x hx).trans (rho_x (west (x,y)))
    exact (h₁ y hy).trans (rho_y (west (x,y)))
  rw [D.side_off hi hh (s.spur_edge he)]
  exact s.belt_rim (by rwa [orient_abs hi] : 2 ≤ |x| ∨ 2 ≤ |i*y|)

theorem land_rim (he : p ∉ Sard.inner) : D.land p = 0 := by
  rcases p with ⟨x,y⟩
  rcases le_total x 0 with h|h
  · rw [D.land_faces (x,y) h,D.side_zero (by norm_num : |(1:ℝ)| = 1) he]
  have hk : (-x,-y) ∉ Sard.inner := by
    intro hh
    have hm := inner_neg hh
    rw [show -(-x,-y) = (x,y) by ext <;> simp] at hm
    exact he hm
  have hb := (D.turn_faces (-x,-y) (neg_nonpos.mpr h)).trans
    (D.side_zero (by norm_num : |(-1:ℝ)| = 1) hk)
  rwa [turn,Function.comp_apply,show -(-x,-y) = (x,y) by ext <;> simp] at hb

theorem land_pos (he : p ∈ Sard.inner) : 0 < D.land p :=
  (s.belt_pos (abs_lt.mpr he.1) (abs_lt.mpr he.2)).trans_le (D.land_ge p.1 p.2)

theorem land_le (p : Plane) : D.land p ≤ 800 := by
  rcases p with ⟨x,y⟩
  rcases le_total x 0 with h|h
  · rw [D.land_faces (x,y) h]
    exact D.side_le _ _ _
  have hb := (D.turn_faces (-x,-y) (neg_nonpos.mpr h)).trans_le (D.side_le _ _ _)
  rwa [turn,Function.comp_apply,show -(-x,-y) = (x,y) by ext <;> simp] at hb

theorem land_interior (hz : (x,y) ∈ frame) (hm : IsLocalMaxOn D.land frame (x,y)) :
    (x,y) ∈ Sard.inner := by
  by_contra hn
  have hmove {s t : ℝ} (hs : s ∈ strip) (ht : t ∈ Ioo (0:ℝ) 1) :
      (1-t)*s ∈ Ioo (-2:ℝ) 2 := by
    constructor <;> linarith [mul_le_mul_of_nonneg_left hs.1 (sub_nonneg.mpr ht.2.le),
      mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr ht.2.le),ht.1]
  have h : (x,y) ∈ strip ×ˢ strip := square_eq.symm ▸ hz
  obtain ⟨t,ht,hb⟩ := nearby hm (fun t => ((1-t)*x,(1-t)*y))
    (by fun_prop) (by simp) (fun _ hu => inner_sub ⟨hmove h.1 hu,hmove h.2 hu⟩)
  rw [D.land_rim hn] at hb
  exact (D.land_pos ⟨hmove h.1 ht,hmove h.2 ht⟩).not_ge hb


theorem no_middle (hy : |y| < 2) : ¬ IsLocalMax D.land (0,y) := by
  intro hm
  have hl : ∀ᶠ u in 𝓝 (0:ℝ), D.land (u,y) ≤ D.land (0,y) :=
    (continuous_id.prodMk continuous_const : Continuous (fun t : ℝ => (t,y))).continuousAt.eventually hm
  obtain ⟨u,h₁,h₂,hh,h₃⟩ := pick_above zero_lt_one (hl.and s.cuts.quiet)
  have hb := (D.land_ge u y).trans hh
  rw [D.land_axis,s.belt_axis,s.belt_exp,show s.B u = 0 from h₃,zero_mul,zero_mul,add_zero] at hb
  have hh' := s.H_up (show |(0:ℝ)| < |u| by rw [abs_zero,abs_of_pos h₁];exact h₁)
    ((abs_of_pos h₁).trans_le h₂.le)
  exact (mul_lt_mul_of_pos_right hh' (s.phi_pos hy)).not_ge hb

theorem face_peak {f : Plane → ℝ} (hf : D.Faces i f) (hi : |i| = 1)
    (hp : p ∈ Sard.inner) (hx : p.1 < 0) (hm : IsLocalMax f p) : p = P := by
  have he : f =ᶠ[𝓝 p] D.side i := by
    filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hx)] with t ht
    exact hf t ht.le
  exact D.side_peak hi ⟨hp.1.1,hx⟩ (abs_lt.mpr hp.2) (hm.congr he)

theorem all_maxima (hp : p ∈ frame) (hm : IsLocalMaxOn D.land frame p) :
    p = P ∨ p = Q := by
  rcases p with ⟨x,y⟩
  have hi := D.land_interior hp hm
  have hk := hm.isLocalMax (mem_of_superset (inner_open.mem_nhds hi) inner_sub)
  rcases lt_trichotomy x 0 with h|rfl|h
  · exact Or.inl (D.face_peak D.land_faces (by norm_num) hi h hk)
  · exact (D.no_middle (abs_lt.mpr hi.2) hk).elim
  have hr : IsLocalMax (turn D.land) (-(x,y)) := by
    apply IsLocalMax.comp_continuous (g:=Neg.neg)
    · simpa using hk
    exact continuous_neg.continuousAt
  have hq := D.face_peak D.turn_faces (by norm_num) (inner_neg hi) (neg_neg_of_pos h) hr
  exact Or.inr (by simpa only [neg_neg,negP] using congrArg Neg.neg hq)

theorem land_ok : Admissible D.land where
  smooth := D.land_smooth
  rim _ _ h := D.land_rim h
  pos _ h := D.land_pos h
  left := D.left_height
  right := D.right_height
  maxima := by
    intro p hp
    refine ⟨D.all_maxima hp,?_⟩
    intro h
    have hh : D.land p = 800 := by rcases h with rfl|rfl;exact D.left_height;exact D.right_height
    apply IsMaxOn.localize
    intro q _
    exact (D.land_le q).trans_eq hh.symm

end Dome

end Sharp
end Grooves
