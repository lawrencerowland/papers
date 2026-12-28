import Grooves.Toll

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
variable {a b d : ℝ} {n i : ℕ} {N : Ruler}

theorem spacing (hn : 0 < n) (i : ℕ) :
    mark n (i+1) - mark n (i+1/2) = 1/(200*n) := by
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold mark
  field_simp
  ring

theorem climb_out (hn : 0 < n) (ha : a ∈ Icc (0:ℝ) 6)
    (hi : i < n) (u v : Plane)
    (hu : rad u.1 u.2 = mark n (i+1/2))
    (hv : rad v.1 v.2 = mark n (i+1)) :
    a - 1/(200*n) ≤ pairMean (hill (train n ha)) v - pairMean (hill (train n ha)) u := by
  have h1 : mark n (i+1) ≤ mark n n :=
    (mark_inc hn).monotone (by exact_mod_cast hi : (i:ℝ)+1 ≤ n)
  have h2 : mark n (i+1/2) ≤ mark n (i+1) := (mark_inc hn).monotone (by linarith)
  rw [mark_last hn] at h1
  have hr : rad u.1 u.2 ≤ 1/16 := by linarith
  have hs : rad v.1 v.2 ≤ 1/16 := by linarith
  have hz : (train n ha).b (mark n (i+1)) = 0 := by
    simpa only [Nat.cast_add,Nat.cast_one] using rim_zero ha hn (i+1)
  rw [avg_cap _ hs,avg_cap _ hr,hv,hu,hz,groove_peak ha hi]
  linarith [spacing hn i]

/-- An explicit lower bound for every walk, without a length limit. -/
theorem forced (hn : 0 < n) (ha : a ∈ Icc (0:ℝ) 6)
    (hh : Landscape.Shared N {hill (train n ha),turn (hill (train n ha))} b d) :
    400 + 2*n*a - 1/100 ≤ b := by
  obtain ⟨T,hT⟩ := hh
  obtain ⟨w,hw,hp⟩ := mean_account (f:=hill (train n ha))
    (hT _ (Or.inl rfl)) (hT _ (Or.inr rfl))
  obtain ⟨c,hc,he⟩ := cross_middle T
  let z (t : ℝ) := rad (T.go t).1 (T.go t).2
  let H := pairMean (hill (train n ha)) ∘ T.go
  have hz : Continuous z := radius_smooth.continuous.comp (Route.Gate.continuous_journey T)
  have h0 : z 0 ≤ mark n 0 := by
    unfold z;rw [T.start]
    norm_num [P,rad,off,centre_left (show (-1:ℝ) ≤ -1/2 by norm_num),mark]
  have hd : z d ≤ mark n 0 := by
    unfold z;rw [T.stop]
    norm_num [Q,rad,off,centre_right (show (1:ℝ)/2 ≤ 1 by norm_num),mark]
  have hmid : mark n n ≤ z c := by
    rw [mark_last hn]
    unfold z
    rw [he,rad]
    nlinarith [sq_nonneg (off 0 (T.go c).2)]
  have hg : H 0 = 800 := by
    unfold H
    rw [Function.comp_apply,T.start,pairMean,show turn (hill (train n ha)) P =
      hill (train n ha) Q by rw [turn,Function.comp_apply,negP]]
    change (hill _ (-1,-1) + hill _ (1,1))/2 = _
    rw [left,right];norm_num
  have hm : H c ≤ 400 := by
    unfold H
    rw [Function.comp_apply,show T.go c = (0,(T.go c).2) from Prod.ext he rfl,
      pairMean,turn_xy,neg_zero]
    linarith [mid_le (train n ha) (T.go c).2,mid_le (train n ha) (-(T.go c).2)]
  have hj := two_sides (h:=H) (k:=a-1/(200*n)) hp hc hz
    (fun i => mark n i) (fun i => mark n (i+1/2)) (by simpa using h0) (by simpa using hd) (n:=n) hmid
    (by
      intro i _
      constructor <;> apply (mark_inc hn).monotone <;> push_cast <;> linarith)
    (by
      intro i hi u v hu hv
      apply climb_out hn ha hi (T.go u) (T.go v) hu
      simpa only [Nat.cast_add,Nat.cast_one] using hv)
  have ee : 2*(n:ℝ)*(a-1/(200*n)) = 2*n*a-1/100 := by
    have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    ring
  linarith

end Grooves
