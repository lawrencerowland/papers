import Grooves.Slices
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

theorem across_y (x y : ℝ) : distW (x,-2-y) = distW (x,y) := by
  change √((x+1)^2+(-2-y+1)^2) = √((x+1)^2+(y+1)^2)
  rw [show -2-y+1 = -(y+1) by ring,neg_sq]

theorem in_left (h : distW (x,y) ≤ s.R) : y ∈ strip := by
  have hu : |y+1| ≤ s.R := (rho_y (west (x,y))).trans h
  rw [abs_le] at hu
  constructor <;> linarith [hu.1,hu.2,s.Rs]

theorem in_belt (h : s.T (x,y) ≠ 0) : y ∈ strip := by
  have hv := s.T_open h
  have hh : |y| < 2 := by
    by_contra! hn
    rw [s.V_edge (Or.inr hn)] at hv
    linarith [s.hp,mul_nonneg (by linarith [s.cp] : 0 ≤ s.c) (abs_nonneg x)]
  exact abs_le.mp hh.le

theorem left_survey (hx : x ≤ 0) :
    SameSlice (fun y => D.land (x,y)) (fun y => turn D.land (x,y)) strip := by
  let A := {y | distW (x,y) ≤ s.R}
  let B := {y | s.T (x,y) ≠ 0}
  have hA : MeasurableSet A :=
    measurableSet_le (distW_cont.measurable.comp (measurable_const.prodMk measurable_id)) measurable_const
  have hB : MeasurableSet B := by
    have hc : Continuous (fun y => s.T (x,y)) :=
      s.T_smooth.continuous.comp (continuous_const.prodMk continuous_id)
    exact (isOpen_ne_fun hc continuous_const).measurableSet
  have ha : Measurable (fun y => D.land (x,y)) :=
    D.land_smooth.continuous.measurable.comp (measurable_const.prodMk measurable_id)
  have hb : Measurable (fun y => turn D.land (x,y)) :=
    (D.land_smooth.continuous.comp continuous_neg).measurable.comp (measurable_const.prodMk measurable_id)
  have hd : Disjoint A B := Set.disjoint_left.mpr fun _ hp hq => (active_clear hq).not_ge hp
  refine SameSlice.complete ha hb hA hB hd (fun _ h => h.elim in_left in_belt) ?_ ?_ ?_
  · apply SameSlice.swap (z:= -2) ha hA
    · intro y
      change distW (x,-2-y) ≤ s.R ↔ distW (x,y) ≤ s.R
      rw [across_y]
    intro y hy
    have he := ((across_y x y).trans_le hy)
    rw [(D.core_pair he).1,(D.core_pair hy).2]
    change D.F (x+1,-2-y+1) = D.F (x+1,-(y+1))
    rw [show -2-y+1 = -(y+1) by ring]
  · apply SameSlice.swap (z:=0) ha hB
    · intro y
      change s.T (x,0-y) ≠ 0 ↔ s.T (x,y) ≠ 0
      rw [zero_sub,s.T_flip]
    intro y hy
    rw [zero_sub,D.actual_band ((s.T_flip x y).trans_ne hy),(D.band_pair hy).2]
  intro y _ h₁ h₂
  exact D.off_pair hx (not_ne_iff.mp h₂) (lt_of_not_ge h₁).le

theorem survey (x : ℝ) :
    SameSlice (fun y => D.land (x,y)) (fun y => turn D.land (x,y)) strip := by
  rcases le_total x 0 with h|h
  · exact D.left_survey h
  have h₁ := SameSlice.turn_col D.land_smooth.continuous (-x)
  rw [neg_neg] at h₁
  exact h₁.trans ((D.left_survey (neg_nonpos.mpr h)).symm.trans
    (SameSlice.turn_col D.land_smooth.continuous x))

theorem column_values (x : ℝ) : columnValues D.land x = columnValues (turn D.land) x :=
  (D.survey x).1

theorem column_measure (x : ℝ) : columnLaw D.land x = columnLaw (turn D.land) x :=
  (D.survey x).2

end Dome

end Sharp
end Grooves
