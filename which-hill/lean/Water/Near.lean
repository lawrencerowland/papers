import Water.CostLimit

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.FixedFloor
open Paired Paired.Sard

open Last
open Down

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


open SixCases Echo
open Thread (finiteAt)
open Together (both)

theorem sixth :
    finiteAt (landscape 98) 400 ∧ feasible (landscape 98) 400 ∧ ¬ both (landscape 98) := by
  rw [finite_case,budget_case,together_case]
  exact ⟨by norm_num,by linarith [endpoint.1.1],by norm_num⟩

theorem sixth_distance :
    (∀ e > 0, ∃ d < 400+e, paid (landscape 98) 400 d) ∧
    (∀ R, ∃ e > 0, ∀ c ∈ Icc (400-e) 400, ∀ b ∈ Ioc 400 (400+e),
        ∃ r > R, IsLeast {z | limited (landscape 98) c b z} r) := by
  have h := price_of_precision (peaks 98).1 (peaks 98).2.2 sixth.1
  exact ⟨h.1,h.2.2 sixth.2.2⟩

/-- A second experiment. Keep the descent exactly 400 and vary the
hill smoothly. Every sufficiently close setting to the right of 98
has a smooth optimal walk, but no common length bound is possible. -/
theorem nearby (R : ℝ) :
    ∃ e > 0, ∀ u ∈ Ioo (98:ℝ) (98+e), Thread.optimum (landscape u) ∧
      ∃ r > R, IsLeast {z | limited (landscape u) 400 400 z} r := by
  have hc : IsClosed {u | limited (landscape u) 400 400 R} :=
    closed (F := landscape) varies.continuous continuous_const continuous_const continuous_const
  have hn : ¬ limited (landscape 98) 400 400 R := fun h =>
    sixth.2.2 ((joint (peaks 98).1).mp (limited_paid h))
  obtain ⟨e,he,hi⟩ := Metric.isOpen_iff.mp hc.isOpen_compl 98 hn
  refine ⟨min e 1,lt_min he zero_lt_one,fun u hu => ?_⟩
  have hu' : u ∈ Ioc (98:ℝ) cutoff :=
    ⟨hu.1,by linarith [hu.2,min_le_right e 1,endpoint.1.1]⟩
  have h := (joint (peaks u).1).mpr ((together_case u).mpr hu')
  obtain ⟨r,hr⟩ := shortest (peaks u).1.smooth.continuous h
  refine ⟨(smooth_case u).mpr hu',r,lt_of_not_ge fun h' => ?_,hr⟩
  have hb : u ∈ Metric.ball (98:ℝ) e := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hu.1.le)]
    linarith [hu.2,min_le_left e 1]
  exact hi hb (relax hr.1 le_rfl le_rfl h')

end Water.FixedFloor
