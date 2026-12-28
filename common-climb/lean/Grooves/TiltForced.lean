import Grooves.TiltSurvey
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

namespace Tilt
open Route
variable (A : Tilt) (B : Pulse) {n i : ℕ} {x y t a b d e : ℝ} {p q u v : Plane} {N : Ruler}

theorem mid_le (y : ℝ) : A.mapH B (0,y) ≤ 400 := by
  have h : bare 0 y - A.cut B (0,y) ≤ 400 := by
    unfold bare crown
    rw [centre_zero]
    linarith [sq_nonneg (offset 0 y),(A.cut_bounds B (0,y)).1]
  simp only [mapH,edge_one (show |(0:ℝ)| ≤ 1.6 by norm_num),one_mul]
  exact (mul_le_mul_of_nonneg_left h (Climb.Ring.edge_nn y)).trans
    (mul_le_of_le_one_left (by norm_num) (edge_le y))

theorem climb_out (hn : 0 < n) (ha : a ∈ Icc (0:ℝ) 6)
    (hi : i < n) (u v : Plane)
    (hu : r2 u.1 u.2 = mark n (i+1/2))
    (hv : r2 v.1 v.2 = mark n (i+1)) :
    a - 1/(200*n) ≤ pairMean (A.mapH (train n ha)) v - pairMean (A.mapH (train n ha)) u := by
  have h1 : mark n (i+1) ≤ mark n n :=
    (mark_inc hn).monotone (by exact_mod_cast hi : (i:ℝ)+1 ≤ n)
  have h2 : mark n (i+1/2) ≤ mark n (i+1) := (mark_inc hn).monotone (by linarith)
  rw [mark_last hn] at h1
  have hr : r2 u.1 u.2 ≤ 1/16 := by linarith
  have hs : r2 v.1 v.2 ≤ 1/16 := by linarith
  have hz : (train n ha).b (mark n (i+1)) = 0 := by
    simpa only [Nat.cast_add,Nat.cast_one] using rim_zero ha hn (i+1)
  rw [A.avg_cap _ hs,A.avg_cap _ hr,hv,hu,hz,groove_peak ha hi]
  linarith [spacing hn i]

/-- An explicit lower bound for every walk, without a length limit. -/
theorem forced (hn : 0 < n) (ha : a ∈ Icc (0:ℝ) 6)
    (hh : Landscape.Shared N {A.mapH (train n ha),turn (A.mapH (train n ha))} b d) :
    400 + 2*n*a - 1/100 ≤ b := by
  obtain ⟨T,hT⟩ := hh
  obtain ⟨w,hw,hp⟩ := mean_account (f:=A.mapH (train n ha))
    (hT _ (Or.inl rfl)) (hT _ (Or.inr rfl))
  obtain ⟨c,hc,he⟩ := cross_middle T
  let z (t : ℝ) := r2 (T.go t).1 (T.go t).2
  let H := pairMean (A.mapH (train n ha)) ∘ T.go
  have hz : Continuous z := r2_smooth.continuous.comp (Route.Gate.continuous_journey T)
  have h0 : z 0 ≤ mark n 0 := by
    unfold z;rw [T.start]
    norm_num [P,r2,offset,axis_id (x:=-1) (by norm_num),mark]
  have hd : z d ≤ mark n 0 := by
    unfold z;rw [T.stop]
    norm_num [Q,r2,offset,axis_id (x:=1) (by norm_num),mark]
  have hmid : mark n n ≤ z c := by
    rw [mark_last hn]
    unfold z
    rw [he,r2]
    nlinarith [sq_nonneg (offset 0 (T.go c).2)]
  have hg : H 0 = 800 := by
    unfold H
    rw [Function.comp_apply,T.start,pairMean,show turn (A.mapH (train n ha)) P =
      A.mapH (train n ha) Q by rw [turn,Function.comp_apply,negP]]
    change (A.mapH _ (-1,-1) + A.mapH _ (1,1))/2 = _
    rw [A.left,A.right];norm_num
  have hm : H c ≤ 400 := by
    unfold H
    rw [Function.comp_apply,show T.go c = (0,(T.go c).2) from Prod.ext he rfl,
      pairMean,A.turn_xy,neg_zero]
    linarith [A.mid_le (train n ha) (T.go c).2,A.mid_le (train n ha) (-(T.go c).2)]
  have hj := two_sides (h:=H) (k:=a-1/(200*n)) hp hc hz
    (fun i => mark n i) (fun i => mark n (i+1/2)) (by simpa using h0) (by simpa using hd) (n:=n) hmid
    (by
      intro i _
      constructor <;> apply (mark_inc hn).monotone <;> push_cast <;> linarith)
    (by
      intro i hi u v hu hv
      apply A.climb_out hn ha hi (T.go u) (T.go v) hu
      simpa only [Nat.cast_add,Nat.cast_one] using hv)
  have ee : 2*(n:ℝ)*(a-1/(200*n)) = 2*n*a-1/100 := by
    have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    ring
  linarith

end Tilt

end Sharp
end Grooves
