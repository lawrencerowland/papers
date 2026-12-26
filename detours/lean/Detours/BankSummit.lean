import Detours.BankLaw

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Bank


open Waves Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

variable {L M : ℝ → ℝ} {N : Plan} {x y z K c t : ℝ}

theorem plain_pos (N : Plan) (L : ℝ → ℝ) (hi : (x,y) ∈ Sard.inner) :
    0 < plain N L (x,y) := by
  rcases le_or_gt y 0 with hy|hy
  · rw [plain_left _ _ _ hy];exact pos _ hi
  rcases le_or_gt (1/32) y with h|h
  · rw [plain_right _ _ _ h];exact pos _ hi
  rw [right_eq _ _ _ hy.le]
  exact mul_pos (taper_pos hi.1) (add_pos_of_pos_of_nonneg (foot_pos hi.2)
    (profile_bound _ _ _ ⟨hy,h.le⟩).1)

theorem plain_rim (hL : Slider L) (N : Plan) (hz : (x,y) ∈ frame)
    (hi : (x,y) ∉ Sard.inner) : plain N L (x,y) = 0 := by
  rcases le_or_gt y 0 with hy|hy
  · rw [plain_left _ _ _ hy];exact rim _ hz hi
  rcases le_or_gt (1/32) y with h|h
  · rw [plain_right _ _ _ h];exact rim _ hz hi
  have hx : x ∉ Ioo (-2:ℝ) 2 := fun hx => hi ⟨hx,by constructor <;> linarith⟩
  have hs : x ∈ strip := ⟨hz.1.1,hz.2.1⟩
  have h0 : profile L y (swing N y) x = 0 := by
    by_contra hn
    have hh := abs_le.mp (profile_in hL h.le hn)
    exact hx ⟨by linarith [hh.1],by linarith [hh.2]⟩
  rw [right_eq _ _ _ hy.le,h0,add_zero]
  rcases not_and_or.mp (show ¬ (-2 < x ∧ x < 2) from hx) with he|he
  · rw [le_antisymm (not_lt.mp he) hs.1];norm_num [taper]
  rw [le_antisymm hs.2 (not_lt.mp he)];norm_num [taper]

theorem interior (hL : Slider L) (hz : (x,y) ∈ frame) (hm : IsLocalMaxOn (plain N L) frame (x,y)) :
    (x,y) ∈ Sard.inner := by
  by_contra hn
  have hmove {s t : ℝ} (hs : s ∈ strip) (ht : t ∈ Ioo (0:ℝ) 1) :
      (1-t)*s ∈ Ioo (-2:ℝ) 2 := by
    constructor <;> linarith [mul_le_mul_of_nonneg_left hs.1 (sub_nonneg.mpr ht.2.le),
      mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr ht.2.le),ht.1]
  have h : (x,y) ∈ strip ×ˢ strip := square_eq.symm ▸ hz
  obtain ⟨t,ht,hb⟩ := nearby hm (fun t => ((1-t)*x,(1-t)*y))
    (by fun_prop) (by simp) (fun _ hu => inner_sub ⟨hmove h.1 hu,hmove h.2 hu⟩)
  rw [plain_rim hL N hz hn] at hb
  exact (plain_pos N L ⟨hmove h.1 ht,hmove h.2 ht⟩).not_ge hb

theorem off_zero (hL : Slider L) (hz : (x,y) ∈ frame)
    (hm : IsLocalMaxOn (plain N L) frame (x,y)) : y ≠ 0 := by
  rintro rfl
  have hi := interior hL hz hm
  have hx : x ∈ strip := Ioo_subset_Icc_self hi.1
  obtain ⟨t,ht,hb⟩ := nearby hm (fun t => (x,-t))
    (by fun_prop) (by simp) (fun _ h => in_square hx ⟨by linarith [h.2],by linarith [h.1]⟩)
  rw [plain_left _ _ _ (neg_nonpos.mpr ht.1.le),plain_left _ _ _ le_rfl,
      left_side _ _ (neg_nonpos.mpr ht.1.le),left_side _ _ le_rfl,
      pass_row,show factor x 0 = 1 by simp [factor],mul_one] at hb
  exact (mul_lt_mul_of_pos_left (middle_rises hx (by
    exact ⟨by linarith [ht.2],by linarith [ht.1]⟩ : -t ∈ Ioo (-1:ℝ) 0))
    (taper_pos hi.1)).not_ge hb

theorem nonempty_profile (hL : Slider L) (hz : (x,y) ∈ frame)
    (hm : IsLocalMaxOn (plain N L) frame (x,y)) (hy : y ∈ Ioc (0:ℝ) (1/32)) :
    profile L y (swing N y) x ≠ 0 := by
  intro hn
  have hi := interior hL hz hm
  have hbnd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : (1-t)*y ∈ Ioo (0:ℝ) y :=
    ⟨mul_pos (sub_pos.mpr ht.2) hy.1,by nlinarith [ht.1,hy.1]⟩
  have hh (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : (1-t)*y ∈ strip :=
    ⟨by linarith [(hbnd t ht).1],by linarith [hy.2,(hbnd t ht).2]⟩
  obtain ⟨t,ht,hb⟩ := nearby hm (fun t => (x,(1-t)*y)) (by fun_prop) (by simp)
    (fun _ h => in_square (Ioo_subset_Icc_self hi.1) (hh _ h))
  have hv := hbnd _ ht
  rw [right_eq _ _ _ hv.1.le,right_eq _ _ _ hy.1.le,hn,add_zero] at hb
  apply hb.not_gt
  exact mul_lt_mul_of_pos_left ((down_base ⟨hv.1.le,(hh t ht).2⟩
    ⟨hy.1.le,by linarith [hy.2]⟩ hv.2).trans_le
      (le_add_of_nonneg_right (profile_bound _ _ _ ⟨hv.1,hv.2.le.trans hy.2⟩).1)) (taper_pos hi.1)

end Bank
end Detours
