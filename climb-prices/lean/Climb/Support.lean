import Climb.Law
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
namespace Climb


variable {x y r : ℝ} {i j : Bool}

theorem small_step : smoothTransition (1/15) < 0.01 := by
  have h₁ : 5 ≤ Real.exp 4 := by linarith [Real.add_one_le_exp 4]
  have h₂ : (5:ℝ)^3 ≤ Real.exp ((3:ℝ)*4) := by
    rw [show (3:ℝ)*4 = (↑(3:ℕ):ℝ)*4 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h₁ 3
  have h₃ : 100 * expNegInvGlue (1/15) < expNegInvGlue (1-1/15) := by
    simp only [expNegInvGlue,if_neg (show ¬(1:ℝ)/15 ≤ 0 by norm_num),
      if_neg (show ¬(1:ℝ)-1/15 ≤ 0 by norm_num)]
    rw [← lt_div_iff₀ (Real.exp_pos _),← Real.exp_sub]
    exact lt_trans (by norm_num at h₂; norm_num; linarith : 100 < Real.exp (3*4))
      (Real.exp_lt_exp.mpr (by norm_num))
  unfold smoothTransition
  rw [div_lt_iff₀ (smoothTransition.pos_denom _)]
  linarith [expNegInvGlue.nonneg (1/15)]

theorem trench_patch (j : Bool) (hx : x ∈ Ioo (1.2:ℝ) 1.35) (hr : r ∈ Ioo (0.14:ℝ) 0.16) :
    780 < trench j x r ∧ trench j x r < 789 := by
  have hh : x ∈ Icc (-1.5:ℝ) 1.4 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have ⟨hb,hu⟩ : 784.8 ≤ bed x ∧ bed x ≤ 788.814 := by
    unfold bed bank
    constructor <;> linarith [hx.1,hx.2,(loss_range x).2,loss_high hh]
  have hX : x ∈ strip := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hd := (trench_drop j hX).antitoneOn
  have ha := (trench_rise j (by linarith [loss_high hh] : 0 < loss x)).monotoneOn
  have hlo : 780 < trench j x 0.15 := by
    rw [trench_M]
    linarith [(cut_range j x).2]
  rcases le_total r 0.15 with h|h
  · have hi : r ∈ Icc (0:ℝ) 0.15 := ⟨by linarith [hr.1],h⟩
    refine ⟨hlo.trans_le (hd hi (by norm_num) h),lt_of_le_of_lt (hd
      (by norm_num : (0.14:ℝ) ∈ Icc 0 0.15) hi hr.1.le) ?_⟩
    have hramp : ramp 0 0.15 0.14 = 1 - smoothTransition (1/15) := by
      rw [← step_flip,ramp]
      norm_num
    rw [trench_before j x (by norm_num),before (by norm_num) le_rfl,Paired.segment,hramp]
    nlinarith [small_step,smoothTransition.nonneg (1/15)]
  have hi : r ∈ Icc (0.15:ℝ) 0.4 := ⟨h,by linarith [hr.2]⟩
  refine ⟨hlo.trans_le (ha (by norm_num) hi h),lt_of_le_of_lt (ha hi
    (by norm_num : (0.16:ℝ) ∈ Icc 0.15 0.4) hr.2.le) ?_⟩
  have hramp : ramp 0.15 0.4 0.16 ≤ smoothTransition (1/15) :=
    smoothTransition.monotone (by norm_num)
  rw [trench_after j x (by norm_num),after (by norm_num) le_rfl,Paired.segment]
  nlinarith [small_step,(base_bounds hX).2.1,ramp_nn 0.15 0.4 0.16]

theorem changes (h : hill i (x,y) ≠ hill j (x,y)) :
    x ∈ Ioo (1.2:ℝ) 1.35 ∧ (y ∈ Ioo (-0.76:ℝ) (-0.74) ∨ y ∈ Ioo (1.49:ℝ) 1.51) ∧
    ∀ k : Bool, 780 < hill k (x,y) ∧ hill k (x,y) < 789 := by
  have hx : x ∈ Ioo (1.2:ℝ) 1.35 := by
    by_contra hn
    have hc (b : Bool) : cut b x = 0 := by
      by_contra hd
      exact hn (cut_places hd)
    apply h
    simp only [hill,raw,trench,hc]
  have hy : y ∈ Ioo (-0.76:ℝ) (-0.74) ∨ y ∈ Ioo (1.49:ℝ) 1.51 := by
    by_contra hn
    apply h
    have hb : y ≤ -0.76 ∨ -0.74 ≤ y ∧ y ≤ 1.49 ∨ 1.51 ≤ y := by
      simp only [mem_Ioo] at hn
      grind
    simp only [hill,same_raw i j x hb]
  refine ⟨hx,hy,?_⟩
  intro k
  have he : edge x = 1 := edge_one (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  simp only [hill,he,one_mul]
  rcases hy with hy|hy
  · rw [row2 k x ⟨by linarith [hy.1],by linarith [hy.2]⟩]
    exact trench_patch k hx ⟨by linarith [hy.1],by linarith [hy.2]⟩
  rw [row6 k x ⟨by linarith [hy.1],by linarith [hy.2]⟩]
  exact trench_patch (!k) hx ⟨by linarith [hy.1],by linarith [hy.2]⟩

theorem low_record (i j : Bool) (p : Plane) : min (hill i p) 400 = min (hill j p) 400 := by
  obtain ⟨x,y⟩ := p
  by_cases he : hill i (x,y) = hill j (x,y)
  · rw [he]
  have h := (changes he).2.2
  rw [min_eq_right (by linarith [(h i).1] : 400 ≤ hill i (x,y)),
    min_eq_right (by linarith [(h j).1] : 400 ≤ hill j (x,y))]

end Climb
