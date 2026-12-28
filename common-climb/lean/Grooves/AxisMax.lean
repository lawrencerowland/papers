import Grooves.SideMax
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

theorem axis_dist (y : ℝ) : distW (-1,y) = |y+1| := by
  simp [distW,west,rho,Real.sqrt_sq_eq_abs]

theorem axis_free (hi : |i| = 1) (hy : |y| < 2) (hv : s.a ≤ |v|)
    (h : |v| < |y|) (hl : |v+1| < |y+1|) (hr : s.R < distW (-1,v))
    (hs : s.spur (-1,y) < s.spur (-1,v)) :
    D.side i (-1,y) < D.side i (-1,v) := by
  have hd : distW (-1,v) < distW (-1,y) := by rw [axis_dist,axis_dist];exact hl
  apply D.collar_gain hi hr hd hs
  have hb (t : ℝ) : s.belt (orient i (-1,t)) = s.H (-1) * s.phi (i*t) := by
    change s.belt (-1,i*t) = _
    rw [s.belt_exp,show s.B (-1) = 0 from s.cuts.out _ (by norm_num),zero_mul,zero_mul,add_zero]
    rfl
  rw [hb,hb]
  apply mul_lt_mul_of_pos_left _ (s.H_pos (by norm_num))
  apply s.phi_strict
  · rwa [orient_abs hi]
  · rwa [orient_abs hi,orient_abs hi]
  rw [orient_abs hi];exact hy.le

theorem axis_close (hi : |i| = 1) (hy : y ≤ 1/10) (hv : -1 < v) (h : v < y)
    (hr : s.R < distW (-1,v)) : D.side i (-1,y) < D.side i (-1,v) := by
  have h1 : v ∈ Icc (-1:ℝ) (1/10) := ⟨hv.le,h.le.trans hy⟩
  have h2 : y ∈ Icc (-1:ℝ) (1/10) := ⟨(hv.trans h).le,hy⟩
  have hs := s.spur_up (-1) hv.le h
  rw [D.up_axis i h1,D.up_axis i h2]
  have hh : s.R ≤ v+1 := by
    rw [axis_dist,abs_of_pos (by linarith : 0 < v+1)] at hr
    exact hr.le
  rcases lt_or_ge (v+1) 1 with h₃|h₃
  · apply joinH_strict s.gp _ hs
    apply D.strict
    · rwa [orient_axis hi hv.le]
    · rw [orient_axis hi hv.le,orient_axis hi (hv.trans h).le];linarith
    rwa [orient_axis hi hv.le]
  have hh₁ := D.outside (orient i (west (-1,v))) (by rw [orient_axis hi hv.le];exact h₃)
  have hh₂ := D.outside (orient i (west (-1,y))) (by rw [orient_axis hi (hv.trans h).le];linarith)
  rw [hh₁,hh₂,joinH_right s.gp (by linarith [s.gap_le,s.hp,s.pos,s.spur_high h2] :
    -s.η+s.gap ≤ s.spur (-1,y)),joinH_right s.gp (by
      linarith [s.gap_le,s.hp,s.pos,s.spur_high h1] : -s.η+s.gap ≤ s.spur (-1,v))]
  exact hs

theorem axis_improves (hi : |i| = 1) (hy : |y| < 2)
    (hd : s.R < distW (-1,y)) : ¬ IsLocalMax (D.side i) (-1,y) := by
  intro hm
  have hc : Continuous fun t : ℝ => ((-1:ℝ),t) := by fun_prop
  have he : ∀ᶠ t in 𝓝 y, s.R < distW (-1,t) ∧ D.side i (-1,t) ≤ D.side i (-1,y) :=
    ((distW_cont.comp hc).continuousAt.eventually (lt_mem_nhds hd)).and (hc.continuousAt.eventually hm)
  rcases lt_trichotomy y (-1) with h|rfl|h
  · obtain ⟨t,hl,hu,hr,ht⟩ := pick_above h he
    apply (D.axis_free hi hy _ _ _ hr (s.spur_down _ hu.le hl)).not_ge ht
    · linarith [neg_le_abs t,s.ah]
    · rw [abs_of_neg (by linarith : t < 0),abs_of_neg (by linarith : y < 0)]
      linarith
    rw [abs_of_neg (by linarith : t+1 < 0),abs_of_neg (by linarith : y+1 < 0)]
    linarith
  · rw [axis_dist,neg_add_cancel,abs_zero] at hd
    linarith [s.Rp]
  rcases le_or_gt y (1/10) with h₁|h₁
  · obtain ⟨t,hl,hu,hr,ht⟩ := pick_below h he
    exact (D.axis_close hi h₁ hl hu hr).not_ge ht
  obtain ⟨t,hl,hu,hr,ht⟩ := pick_below h₁ he
  apply (D.axis_free hi hy _ _ _ hr (s.spur_up _ (by linarith) hu)).not_ge ht
  · linarith [le_abs_self t,s.ah]
  · rw [abs_of_pos (by linarith : t > 0),abs_of_pos (by linarith : y > 0)]
    exact hu
  rw [abs_of_pos (by linarith : t+1 > 0),abs_of_pos (by linarith : y+1 > 0)]
  linarith

theorem side_peak (hi : |i| = 1) (hx : x ∈ Ioo (-2:ℝ) 0) (hy : |y| < 2)
    (hm : IsLocalMax (D.side i) (x,y)) : (x,y) = P := by
  rcases le_or_gt (distW (x,y)) s.R with h|h
  · exact D.side_near hi h hm
  by_cases ht : s.T (x,y) = 0
  · have hm' := D.side_horizontal hi
      (show -x ∈ Ioo (0:ℝ) 2 from ⟨neg_pos.mpr hx.2,by linarith [hx.1]⟩) hy
      (by simpa only [neg_neg] using h) (by simpa only [neg_neg] using ht)
      (by simpa only [neg_neg] using hm)
    have hx₁ : x = -1 := by linarith
    subst x
    exact (D.axis_improves hi hy h hm).elim
  exact (D.side_active hi hx.2 hy ht hm).elim

end Dome

end Sharp
end Grooves
