import Grooves.Peaks
import Landscape.Diagonal
import Landscape.Finite

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
variable (B : Pulse) {x y : ℝ}

/-- Average terrain used only as a certificate for the cost of one common walk. -/
def pairMean (f : Plane → ℝ) (p : Plane) : ℝ := (f p + turn f p)/2

theorem turn_xy (x y : ℝ) : turn (hill B) (x,y) = hill B (-x,-y) := rfl

theorem off_neg (x y : ℝ) : off (-x) (-y) = -off x y := by
  rw [off,off,centre_odd]
  ring

theorem avg_cap (h : rad x y ≤ 1/16) :
    pairMean (hill B) (x,y) = 800-rad x y-B.b (rad x y) := by
  have hn := (rad_neg x y).trans_le h
  rw [pairMean,turn_xy,cap B h,cap B hn,loss,loss,rad_neg,off_neg]
  ring

theorem agree_away (h : 1/32 ≤ rad x y) :
    turn (hill B) (x,y) = hill B (x,y) := by
  have hn := h.trans_eq (rad_neg x y).symm
  rw [turn_xy]
  simp only [hill,Climb.Ring.edge_even,groundModel,loss_zero B h,loss_zero B hn,
    plain,crown,off_neg,centre_odd,neg_sq]

theorem difference (n : ℕ) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 6) (p : Plane) :
    |hill (train n ha) p - turn (hill (train n ha)) p| ≤ 2*a := by
  rcases p with ⟨x,y⟩
  by_cases h : 1/32 ≤ rad x y
  · rw [agree_away _ h,sub_self,abs_zero]
    linarith [ha.1]
  have hc : rad x y ≤ 1/16 := by linarith
  have hn := (rad_neg x y).trans_le hc
  have hu (z : ℝ) : (train n ha).b z ≤ a := by
    obtain ⟨h0,h1⟩ := taper_bounds z
    change waves n a z ≤ _
    unfold waves
    exact (mul_le_of_le_one_right (mul_nonneg ha.1 h0)
      (by linarith [Real.neg_one_le_cos ((100*z-1)*n*(2*π))])).trans
      (mul_le_of_le_one_right ha.1 h1)
  have hp (u v : ℝ) := (loss_bounds (train n ha) u v).2.trans
    (mul_le_mul_of_nonneg_left (hu _) (by norm_num))
  rw [turn_xy,cap _ hc,cap _ hn,rad_neg,abs_le]
  constructor <;> linarith [hp x y,hp (-x) (-y),
    (loss_bounds (train n ha) x y).1,(loss_bounds (train n ha) (-x) (-y)).1]

/-- Each affected column is rearranged by reflecting just a short interval. -/
def zone (x : ℝ) := Icc (centre x-1/4) (centre x+1/4)
def swapY (x y : ℝ) := 2*centre x-y

theorem swap_twice (x y : ℝ) : swapY x (swapY x y) = y := by unfold swapY; ring

theorem swap_mem (x y : ℝ) : swapY x y ∈ zone x ↔ y ∈ zone x := by
  simp only [zone,mem_Icc,swapY]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem zone_abs (h : y ∈ zone x) : |y| ≤ 1.6 := by
  obtain ⟨ha,hb⟩ := abs_le.mp (centre_bound x)
  rw [abs_le]
  constructor <;> linarith [h.1,h.2]

theorem zone_in (x : ℝ) : zone x ⊆ strip := by
  intro y h
  obtain ⟨ha,hb⟩ := abs_le.mp (zone_abs h)
  constructor <;> linarith

theorem inside_zone (h : y ∈ zone x) :
    turn (hill B) (x,y) = hill B (x,swapY x y) := by
  have he := edge_one (zone_abs ((swap_mem x y).mpr h))
  have hs : off x (swapY x y) = -off x y := by unfold off swapY;ring
  have hr : rad x (swapY x y) = rad x y := by rw [rad,rad,hs,neg_sq]
  rw [turn_xy]
  simp only [hill,Climb.Ring.edge_even,edge_one (zone_abs h),he,groundModel,
    plain,crown,loss,rad_neg,hr,off_neg,hs,centre_odd,neg_sq]

theorem outside_zone (h : y ∉ zone x) :
    turn (hill B) (x,y) = hill B (x,y) := by
  apply agree_away
  by_contra! ht
  have hu := abs_le.mp (close_to_centre (show rad x y ≤ 1/16 by linarith)).2.2.1
  unfold off at hu
  exact h ⟨by linarith [hu.1],by linarith [hu.2]⟩

theorem columns (x : ℝ) :
    columnValues (hill B) x = columnValues (turn (hill B)) x := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y,hy,rfl⟩
    by_cases h : y ∈ zone x
    · have hs := (swap_mem x y).mpr h
      exact ⟨_,zone_in _ hs,by simpa only [swap_twice] using inside_zone B hs⟩
    exact ⟨y,hy,outside_zone B h⟩
  rintro _ ⟨y,hy,rfl⟩
  by_cases h : y ∈ zone x
  · exact ⟨_,zone_in _ ((swap_mem x y).mpr h),(inside_zone B h).symm⟩
  exact ⟨y,hy,(outside_zone B h).symm⟩

def columnLaw (f : Plane → ℝ) (x : ℝ) :=
  Measure.map (fun y => f (x,y)) (volume.restrict strip)

theorem column_laws (x : ℝ) : columnLaw (hill B) x = columnLaw (turn (hill B)) x := by
  have hm : MeasurableSet (zone x) := measurableSet_Icc
  have hp : MeasurePreserving (swapY x) (volume.restrict (zone x))
      (volume.restrict (zone x)) := by
    have e : (swapY x) ⁻¹' (zone x) = zone x := Set.ext (swap_mem x)
    have p : MeasurePreserving (swapY x) volume volume :=
      Measure.measurePreserving_sub_left (volume : Measure ℝ) (2*centre x)
    simpa only [e] using p.restrict_preimage hm
  have m₁ : Measurable (fun y => hill B (x,y)) :=
    (smooth B).continuous.measurable.comp (measurable_const.prodMk measurable_id)
  have m₂ : Measurable (fun y => turn (hill B) (x,y)) :=
    (turn_ok (admissible B)).smooth.continuous.measurable.comp (measurable_const.prodMk measurable_id)
  unfold columnLaw
  rw [← Measure.restrict_add_restrict_compl (μ:=volume.restrict strip) hm,
    Measure.map_add _ _ m₁,Measure.map_add _ _ m₂,Measure.restrict_restrict hm,
    inter_eq_self_of_subset_left (zone_in x)]
  congr 1
  · conv_lhs => rw [← hp.map_eq,Measure.map_map m₁ hp.measurable]
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem hm] with y hy
    exact (inside_zone B hy).symm
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem hm.compl] with y hy
  exact (outside_zone B hy).symm

end Grooves
