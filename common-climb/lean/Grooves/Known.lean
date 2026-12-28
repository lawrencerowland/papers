import Grooves.Downhill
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

variable {f : Plane → ℝ}

theorem up_axis (i : ℝ) (h : y ∈ Icc (-1:ℝ) (1/10)) :
    D.side i (-1,y) = joinH s.gap (D.F (orient i (west (-1,y)))) (s.spur (-1,y)) := by
  apply s.layer_spur
  have hb : s.B (-1) = 0 := s.cuts.out _ (by norm_num)
  change s.belt (-1,i*y)+3*s.gap ≤ s.spur (-1,y)
  rw [s.belt_exp,hb,zero_mul,zero_mul,add_zero]
  have hu := s.spur_high h
  unfold Spec.gap
  linarith [(s.V_bound (-1) (i*y)).2,s.pos]

theorem a_radius (s : Spec) : s.R-1 < -s.a := by
  apply lt_of_mul_lt_mul_left _ s.lp.le
  linarith [s.length_R,s.aw,s.hp]

theorem orient_axis (hi : |i| = 1) (hy : -1 ≤ y) : rho (orient i (west (-1,y))) = y+1 := by
  rw [oriented_rho hi]
  simp only [west,rho,neg_add_cancel,zero_pow (show 2 ≠ 0 by decide),zero_add,Real.sqrt_sq_eq_abs]
  exact abs_of_nonneg (by linarith)

theorem axis_down (hi : |i| = 1) (hy : s.R-1 ≤ y) (hu : y ≤ v) (hv : v ≤ 1/10) :
    D.side i (-1,v) ≤ D.side i (-1,y) := by
  have hy₁ : -1 ≤ y := by linarith [s.Rp]
  rw [D.up_axis i (show v ∈ Icc (-1:ℝ) (1/10) from ⟨hy₁.trans hu,hv⟩),
    D.up_axis i (show y ∈ Icc (-1:ℝ) (1/10) from ⟨hy₁,hu.trans hv⟩)]
  refine joinH_mono s.gp (D.collar _ _ ?_ ?_) ?_
  · rw [orient_axis hi hy₁];linarith
  · rw [orient_axis hi hy₁,orient_axis hi (hy₁.trans hu)];linarith
  rcases hu.eq_or_lt with rfl|h
  · exact le_rfl
  exact (s.spur_up _ hy₁ h).le

theorem across_dist (hi : |i| = 1) (x : ℝ) :
    s.R ≤ rho (orient i (west (x,i*s.a))) := by
  rw [oriented_rho hi]
  have hh := abs_le.mp (orient_abs hi s.a |>.trans (abs_of_pos s.ap)).le
  apply le_trans _ (rho_y _)
  change s.R ≤ |i*s.a+1|
  linarith [hh.1,a_radius s,le_abs_self (i*s.a+1)]

theorem side_walk (hi : |i| = 1) (i' : ℝ) : s.belt (i',i*(i*s.a)) = s.H i' := by
  rw [← mul_assoc,orient_sq hi,one_mul,s.belt_exit]

theorem across_down (hi : |i| = 1) :
    AntitoneOn (fun x => D.side i (x,i*s.a)) band := by
  intro x hx u hu h
  have hx₁ : -1 ≤ x := hx.1
  change D.side i (u,i*s.a) ≤ D.side i (x,i*s.a)
  rw [side_def,side_def,side_walk hi,side_walk hi]
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  have hu' : |x+1| < |u+1| := by
    rw [abs_of_nonneg (by linarith : 0 ≤ x+1),abs_of_nonneg (by linarith : 0 ≤ u+1)]
    linarith
  apply s.layer_mono (s.H_anti hx hu h.le) _ (s.spur_across hu' _).le
  apply D.collar _ _ (across_dist hi _)
  exact (rho_strict (p:=(x+1,i*(i*s.a+1))) (q:=(u+1,i*(i*s.a+1))) (show (x+1)^2+(i*(i*s.a+1))^2 < (u+1)^2+(i*(i*s.a+1))^2
    by nlinarith)).le

theorem walk_to_middle (hi : |i| = 1) (hf : D.Faces i f) :
    Down f P (0,i*s.a) := by
  have ha := abs_le.mp (orient_abs hi s.a |>.trans (abs_of_pos s.ap)).le
  have h₁ : s.R-1 ≤ i*s.a := (a_radius s).le.trans ha.1
  have h₂ : i*s.a ≤ 1/10 := by linarith [s.ah,ha.2]
  have hy : i*s.a ∈ strip := ⟨by linarith [s.ah,ha.1],by linarith⟩
  have hv : Down f (-1,s.R-1) (-1,i*s.a) := by
    apply Down.segment (γ:=fun y => (-1,y)) (by fun_prop) h₁
    · intro y h
      exact Climb.on_frame (by norm_num [strip]) ⟨by linarith [h.1,s.Rp],by linarith [h.2]⟩
    intro y h v hv hyv
    change f (-1,v) ≤ f (-1,y)
    rw [hf _ (show (-1:ℝ) ≤ 0 by norm_num),hf _ (show (-1:ℝ) ≤ 0 by norm_num)]
    exact D.axis_down hi h.1 hyv (hv.2.trans h₂)
  have ht : Down f (-1,i*s.a) (0,i*s.a) := by
    apply Down.segment (γ:=fun x => (x,i*s.a)) (by fun_prop) (by norm_num : (-1:ℝ) ≤ 0)
    · intro x h
      exact Climb.on_frame ⟨by linarith [h.1],by linarith [h.2]⟩ hy
    intro x hx u hu h
    change f (u,i*s.a) ≤ f (x,i*s.a)
    rw [hf _ hu.2,hf _ hx.2]
    exact D.across_down hi hx hu h
  exact (D.leave_peak hi hf).trans (hv.trans ht)

theorem left_height : D.land P = 800 := by
  have h0 : west P = 0 := by ext <;> norm_num [P,west]
  have h : distW P ≤ s.R := by rw [distW,h0,rho_origin];exact s.Rp.le
  rw [D.land_faces P (by norm_num [P]),D.side_core (by norm_num : |(1:ℝ)| = 1) h,h0,
    show orient 1 0 = 0 by simp [orient],D.top]

theorem right_height : D.land Q = 800 := by
  have h0 : west P = 0 := by ext <;> norm_num [P,west]
  have h : distW P ≤ s.R := by rw [distW,h0,rho_origin];exact s.Rp.le
  rw [← negP]
  change turn D.land P = _
  rw [D.turn_faces P (by norm_num [P]),D.side_core (by norm_num : |(-1:ℝ)| = 1) h,h0,
    show orient (-1) 0 = 0 by simp [orient],D.top]

theorem mid : D.land (0,s.a) = 400 := by rw [D.land_axis,s.belt_exit,s.H_start]

theorem mid_le (y : ℝ) : D.land (0,y) ≤ 400 := by
  rw [D.land_axis,s.belt_axis,Spec.V]
  change s.H 0*s.phi y ≤ 400
  rw [s.H_start]
  linarith [(s.phi_bounds y).2]

theorem known (N : Ruler) : ∃ d, fitsR N D.land d 400 := by
  have ha := D.walk_to_middle (by norm_num : |(1:ℝ)| = 1) D.land_faces
  have hb := (D.walk_to_middle (by norm_num : |(-1:ℝ)| = 1) D.turn_faces).flip
  rw [one_mul] at ha
  rw [negP,show -((0:ℝ),-1*s.a) = (0,s.a) by ext <;> simp] at hb
  obtain ⟨d,hd⟩ := ha N
  obtain ⟨e,he⟩ := hb N
  have h := hd.join (turn_back he)
  rw [D.left_height,D.mid] at h
  exact ⟨d+e,by norm_num at h;exact h⟩

end Dome

end Sharp
end Grooves
