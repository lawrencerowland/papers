import Climb.Price
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
namespace Climb


theorem edge_eq (x : ℝ) : edge x = smoothTransition ((2-|x|)/0.4) := by
  rcases le_total 0 x with h|h
  · rw [edge,after (by norm_num) (by linarith : -1.6 ≤ x),one_mul,abs_of_nonneg h,ramp]
    congr 1
    ring
  rw [edge,after (by norm_num) (by linarith : -1.6 ≤ -x),mul_one,abs_of_nonpos h,ramp]
  congr 1
  ring

theorem pulse_eq (r : ℝ) : pulse r = 1 - smoothTransition (100 * |r-0.15|) := by
  rcases le_total r 0.15 with h|h
  · rw [pulse,before (by norm_num) h,sub_zero,← step_flip,ramp,
      abs_of_nonpos (sub_nonpos.mpr h)]
    congr 1
    ring
  rw [pulse,after (by norm_num) h,ramp,abs_of_nonneg (sub_nonneg.mpr h)]
  congr 2
  ring

theorem off_map (i : Bool) (p : Plane) (hp : p ∉ frame) : hill i p = 0 := by
  obtain ⟨x,y⟩ := p
  rw [← square_eq] at hp
  by_cases hx : x ∈ strip
  · have hy : y ∉ strip := fun h => hp ⟨hx,h⟩
    simp only [strip,mem_Icc,not_and] at hy
    rcases le_or_gt (-2) y with h|h
    · have k : 2 ≤ y := le_of_not_ge (hy h)
      have H : ∀ a b : ℝ, a < b → b ≤ 2 → ramp a b y = 1 :=
        fun _ _ hab hb => after hab (hb.trans k)
      simp only [hill,raw,trench_R i x (by linarith : 0.4 ≤ y+0.9),
        trench_R (!i) x (by linarith : 0.4 ≤ y-1.35),
        H (-2) (-1) (by norm_num) (by norm_num),H (-1) (-0.9) (by norm_num) (by norm_num),
        H (-0.5) 0 (by norm_num) (by norm_num),H 0 1 (by norm_num) (by norm_num),
        H 1 1.35 (by norm_num) (by norm_num),H 1.75 2 (by norm_num) (by norm_num)]
      ring
    have H : ∀ a b : ℝ, a < b → -2 ≤ a → ramp a b y = 0 :=
      fun _ _ hab ha => before hab (h.le.trans ha)
    simp only [hill,raw,trench_L i x (by linarith : y+0.9 ≤ 0),
      trench_L (!i) x (by linarith : y-1.35 ≤ 0),
      H (-2) (-1) (by norm_num) (by norm_num),H (-1) (-0.9) (by norm_num) (by norm_num),
      H (-0.5) 0 (by norm_num) (by norm_num),H 0 1 (by norm_num) (by norm_num),
      H 1 1.35 (by norm_num) (by norm_num),H 1.75 2 (by norm_num) (by norm_num)]
    ring
  have hh : 2 < |x| := lt_of_not_ge fun h => hx (abs_le.mp h)
  simp only [hill,edge_eq,smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh.le) (by norm_num : (0:ℝ) ≤ 0.4)),zero_mul]

end Climb
