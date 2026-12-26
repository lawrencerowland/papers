import Water.Ramble

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Echo
open Paired Paired.Sard

open Last Thread

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}

theorem JoinAt.chosen (hr : JoinAt u r) : optimum (terrain u) := by
  have hj : Ramble.Join (rule u) (fun _ => 0) r :=
    ⟨hr.bounds,hr.meets,rfl,rfl,continuous_const,fun _ => by norm_num [strip],hr.climbs⟩
  exact hj.chosen fun _ => rfl

theorem sufficient (hu : 0 < u) (ha : radius u < 1/16) (hh : Antitone (profile u 0)) :
    optimum (terrain u) := by
  obtain ⟨_,hr⟩ := meets_crest hu ha hh
  exact hr.chosen

theorem optimum_feasible {f : Plane → ℝ} (h : optimum f) : feasible f 400 := by
  obtain ⟨X,Y,hw,_,hb,_⟩ := h
  exact ⟨X,Y,hw,hb⟩

end Water.Echo
