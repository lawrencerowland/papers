import Detours.Interpolation

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Jump

variable {x y : ℕ → ℝ} {r : ℝ}

theorem step_prod (hr : 0 < r) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    a*smoothTransition (a/r) < b*smoothTransition (b/r) := by
  have hm := smoothTransition.monotone (div_le_div_of_nonneg_right hab.le hr.le)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm ha)
    (mul_lt_mul_of_pos_right hab (smoothTransition.pos_of_pos (div_pos (ha.trans_lt hab) hr)))

theorem ordered_label (hx : Levels x) (hy : Levels y) (hr : 0 < r) :
    StrictMono (label x y r) := by
  let f := label x y r
  have left : StrictMonoOn f (Iic (x 0)) := by
    intro s hs t ht h
    unfold f
    rw [label_left hx y hr hs,label_left hx y hr ht]
    exact sub_lt_sub_left (step_prod hr (sub_nonneg.mpr ht) (by linarith)) _
  have right : StrictMonoOn f (Ici 400) := by
    intro s hs t ht h
    unfold f
    rw [label_right hx hy hr hs,label_right hx hy hr ht]
    exact add_lt_add_left (step_prod hr (sub_nonneg.mpr hs) (by linarith)) _
  have up (n : ℕ) : StrictMonoOn f (Icc (x n) (x (n+1))) := by
    intro s hs t ht h
    unfold f
    rw [interval_value hx y hr hs,interval_value hx y hr ht]
    exact segment_up (hx.next _) (hy.next _) hs ht h
  have centre : StrictMonoOn f (Icc (x 0) 400) := by
    intro s hs t ht h
    obtain ⟨i,hi⟩ := hx.covers hs.1 (h.trans_le ht.2)
    have hb : f s < y (i+1) :=
      (up i ⟨hi.1,hi.2.le⟩ (right_mem_Icc.mpr (hx.next i).le) hi.2).trans_eq (knot hx y hr _)
    rcases ht.2.eq_or_lt with rfl|ht'
    · exact hb.trans ((hy.low _).trans_eq (label_top hx hy hr).symm)
    obtain ⟨j,hj⟩ := hx.covers ht.1 ht'
    rcases le_or_gt j i with he|he
    · have hg := hx.rise.monotone (Nat.succ_le_succ he)
      exact up i ⟨hi.1,hi.2.le⟩ ⟨hi.1.trans h.le,hj.2.le.trans hg⟩ h
    have hg : y j ≤ f t := (knot hx y hr j).symm.le.trans
      ((up j).monotoneOn (left_mem_Icc.mpr (hx.next _).le) ⟨hj.1,hj.2.le⟩ hj.1)
    exact hb.trans_le ((hy.rise.monotone he).trans hg)
  have g := left.union centre isGreatest_Iic (isLeast_Icc (hx.low 0).le)
  apply StrictMonoOn.Iic_union_Ici _ right
  apply g.mono
  intro t ht
  exact (le_total t (x 0)).imp_right (fun h => ⟨h,ht⟩)

theorem outside (hx : Levels x) (hy : Levels y) (he : x 0 = y 0) (hr : 0 < r)
    {s : ℝ} (h : s ≤ x 0-r ∨ 400+r ≤ s) : label x y r s = s := by
  rcases h with h|h
  · rw [label_left hx y hr (by linarith : s ≤ x 0),
      smoothTransition.one_of_one_le ((le_div_iff₀ hr).mpr (by linarith : 1*r ≤ x 0-s)),he]
    ring
  rw [label_right hx hy hr (by linarith : 400 ≤ s),
    smoothTransition.one_of_one_le ((le_div_iff₀ hr).mpr (by linarith : 1*r ≤ s-400))]
  ring

end Jump
end Detours
