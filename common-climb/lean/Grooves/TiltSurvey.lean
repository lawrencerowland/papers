import Grooves.TiltPeaks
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

theorem turn_xy (x y : ℝ) : turn (A.mapH B) (x,y) = A.mapH B (-x,-y) := rfl

theorem agree_away (h : 1/32 ≤ r2 x y) :
    turn (A.mapH B) (x,y) = A.mapH B (x,y) := by
  have hn := h.trans_eq (r2_neg x y).symm
  rw [A.turn_xy,mapH,mapH,A.cut_off B h,A.cut_off B hn]
  simp only [Climb.Ring.edge_even,bare,crown,off_neg,centre_odd,neg_sq]

theorem avg_cap (h : r2 x y ≤ 1/16) :
    pairMean (A.mapH B) (x,y) = 800-r2 x y-B.b (r2 x y) := by
  have hn := (r2_neg x y).trans_le h
  rw [pairMean,A.turn_xy,A.cap B h,A.cap B hn]
  have hh : probe (-x,-y) = reflect (probe (x,y)) := probe_neg (x,y)
  simp only [cut,hh,dir_reflect,Fan.opening_reflect,r2_neg]
  ring

theorem plane_close (n : ℕ) (ha : a ∈ Icc (0:ℝ) 6) (p : Plane) :
    back p-A.mapH (train n ha) p ∈ Icc (0:ℝ) (2*a) := by
  have hu (z : ℝ) : (train n ha).b z ≤ a := by
    obtain ⟨h0,h1⟩ := taper_bounds z
    change waves n a z ≤ _
    unfold waves
    exact (mul_le_of_le_one_right (mul_nonneg ha.1 h0)
      (by linarith [Real.neg_one_le_cos ((100*z-1)*n*(2*π))])).trans
      (mul_le_of_le_one_right ha.1 h1)
  have hd := A.cut_bounds (train n ha) p
  have ht := hd.2.trans (mul_le_mul_of_nonneg_left (hu _) (by norm_num))
  have h0 := mul_nonneg (Climb.Ring.edge_nn p.1) (Climb.Ring.edge_nn p.2)
  have h1 := mul_le_one₀ (edge_le p.1) (Climb.Ring.edge_nn p.2) (edge_le p.2)
  rw [back,mapH,← mul_sub,sub_sub_cancel]
  exact ⟨mul_nonneg h0 hd.1,(mul_le_of_le_one_left hd.1 h1).trans ht⟩

theorem back_eq (p : Plane) : back (-p) = back p := by
  simp only [back,Prod.fst_neg,Prod.snd_neg,Climb.Ring.edge_even,bare,crown,off_neg,centre_odd,neg_sq]

theorem turned_close (n : ℕ) (ha : a ∈ Icc (0:ℝ) 6) (p : Plane) :
    back p-turn (A.mapH (train n ha)) p ∈ Icc (0:ℝ) (2*a) := by
  rw [← back_eq p]
  exact A.plane_close n ha (-p)

theorem difference (n : ℕ) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 6) (p : Plane) :
    |A.mapH (train n ha) p - turn (A.mapH (train n ha)) p| ≤ 2*a := by
  obtain ⟨h₁,h₂⟩ := A.plane_close n ha p
  obtain ⟨h₃,h₄⟩ := A.turned_close n ha p
  exact abs_le.mpr ⟨by linarith,by linarith⟩


def zone (x : ℝ) := Icc (axis x-1/4) (axis x+1/4)
def swapY (x y : ℝ) := 2*axis x-y

theorem swap_mem (x y : ℝ) : swapY x y ∈ zone x ↔ y ∈ zone x := by
  simp only [zone,mem_Icc,swapY]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem zone_abs (h : y ∈ zone x) : |y| ≤ 1.6 := by
  obtain ⟨ha,hb⟩ := abs_le.mp (axis_bound x)
  rw [abs_le]
  constructor <;> linarith [h.1,h.2]

theorem zone_in (x : ℝ) : zone x ⊆ strip := by
  intro y h
  obtain ⟨ha,hb⟩ := abs_le.mp (zone_abs h)
  constructor <;> linarith


theorem inside_zone (h : y ∈ zone x) :
    turn (A.mapH B) (x,y) = A.mapH B (x,swapY x y) := by
  have he := edge_one (zone_abs ((swap_mem x y).mpr h))
  have hs : offset x (swapY x y) = -offset x y := by unfold offset swapY;ring
  have hr : r2 x (swapY x y) = r2 x y := by rw [r2,r2,hs,neg_sq]
  have hx : probe (-x,-y) = probe (x,swapY x y) := by simp [probe,off_neg,hs]
  rw [A.turn_xy]
  simp only [mapH,Climb.Ring.edge_even,edge_one (zone_abs h),he,
    bare,crown,cut,hx,r2_neg,hr,off_neg,hs,centre_odd,neg_sq]

theorem outside_zone (h : y ∉ zone x) :
    turn (A.mapH B) (x,y) = A.mapH B (x,y) := by
  apply A.agree_away
  by_contra! ht
  have hu := abs_le.mp (r2_small (show r2 x y ≤ 1/16 by linarith)).2.2.1
  unfold offset at hu
  exact h ⟨by linarith [hu.1],by linarith [hu.2]⟩

theorem survey (x : ℝ) : SameSlice (fun y => A.mapH B (x,y))
    (fun y => turn (A.mapH B) (x,y)) strip := by
  have ha : Measurable (fun y => A.mapH B (x,y)) :=
    (A.map_smooth B).continuous.measurable.comp (measurable_const.prodMk measurable_id)
  have hb : Measurable (fun y => turn (A.mapH B) (x,y)) :=
    (turn_ok (A.admissible B)).smooth.continuous.measurable.comp (measurable_const.prodMk measurable_id)
  have hm : MeasurableSet (zone x) := measurableSet_Icc
  refine SameSlice.complete ha hb hm MeasurableSet.empty (by simp)
    (by simpa using zone_in x) (SameSlice.swap (z:=2*axis x) ha hm (swap_mem x)
      (fun _ h => (A.inside_zone B h).symm)) ?_ (fun y _ h _ => (A.outside_zone B h).symm)
  exact SameSlice.same MeasurableSet.empty (by simp)

end Tilt

end Sharp
end Grooves
