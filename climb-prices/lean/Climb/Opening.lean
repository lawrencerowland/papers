import Climb.Contours
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
namespace Climb.Ring


variable {x y t η u : ℝ} {i b : Bool} {k : ℕ}

theorem free_chart (k b η u) (hy : 0 ≤ y) (ht : long y ≤ 0.5) :
    chart k b η u (centre k (long y)) y = high η (mark u (centre k (long y))) (long y) := by
  have hx := centre_small k (long y)
  have hh := layer_mid hx y
  rw [chart_raw _ _ _ _ (hh.le.trans ht),hh,raw]
  rcases le_or_gt (long y) 0.1 with h|h
  · rw [depth_left _ _ h,mul_zero,zero_mul,sub_zero]
  have hr := layer_start hx (h.le.trans hh.ge)
  rw [abs_of_nonneg hy] at hr
  rw [free _ _ hr.le,zero_mul,zero_mul,sub_zero]

theorem gap_line (he : Small η) (k b u) (hy : 0 < y)
    (ht : long y ∈ Ioc (0.1:ℝ) 0.5) :
    Higher (chart k b η u) (centre k (long y)) y := by
  intro r hr
  have hh : ∀ᶠ z in 𝓝 y, 0.1 < long z ∧ |centre k (long z) - centre k (long y)| < r := by
    have hc : Continuous (fun z => centre k (long z)) := (centre_smooth k).continuous.comp long_smooth.continuous
    exact (long_smooth.continuous.continuousAt.eventually (lt_mem_nhds ht.1)).and
      (hc.continuousAt.eventually (show ∀ᶠ z in 𝓝 (centre k (long y)), |z-centre k (long y)| < r by
        simpa only [← Real.dist_eq] using
          (show ∀ᶠ z in 𝓝 (centre k (long y)), dist z (centre k (long y)) < r from Metric.ball_mem_nhds _ hr)))
  obtain ⟨s,hs,hs',hh'⟩ := within_real hh hr
  obtain ⟨Y,hY,hY'⟩ := down_near hs hy
  obtain ⟨hl,hm⟩ := hh' _ hY'
  have hy' := (box_in (x := 0) (y := y) (by rw [layer_mid (by norm_num)]; exact ht.2)).2
  have hv := long_step (by linarith : |y| ≤ 1)
    (show |Y| < |y| by rw [abs_of_pos hY.1,abs_of_pos hy];exact hY.2)
  refine ⟨_,_,hm,hY'.trans_le hs',?_⟩
  rw [free_chart _ _ _ _ hy.le ht.2,free_chart _ _ _ _ hY.1.le (hv.le.trans ht.2),
    high_same η _ 0 ht.1.le,high_same η _ 0 hl.le]
  exact high_anti he (by norm_num : (0:ℝ) ∈ Ico 0 1) (long_range _) (long_range _) hv

theorem gap_move (he : Small η) (k b u) (ht : layer x y ∈ Ioo (0.1:ℝ) 0.5)
    (hw : openCost k x y (layer x y) ≠ 1) (hn : x ≠ centre k (layer x y)) :
    Higher (chart k b η u) x y := by
  intro r hr
  obtain ⟨hp,hv,hx⟩ := in_gap hw
  have hy := layer_start hx.le ht.1.le
  rw [abs_of_pos hp] at hy
  obtain ⟨X,hX,hl,_⟩ := closer hn hr
  have hx' : |X| < 1.2 := by
    obtain ⟨hc,hc'⟩ := centre_range k (layer x y)
    have hlo := hl.trans hv
    rw [abs_lt] at hlo
    exact abs_lt.mpr ⟨by linarith [hlo.1],by linarith [hlo.2]⟩
  have hh : layer X y = layer x y := by rw [layer_mid hx'.le,layer_mid hx.le]
  have ho : openCost k X y (layer x y) < openCost k x y (layer x y) := by
    simp only [openCost,window_right hy.le,mul_one]
    exact sub_lt_sub_left (bump_grows hv hl) _
  have heq (a : ℝ) : lift b a y = 0 := by simp [lift,window_left (neg_nonpos.mpr hp.le)]
  have hxt : x ∈ strip := ⟨by linarith [(abs_lt.mp hx).1],by linarith [(abs_lt.mp hx).2]⟩
  have hyt : |y| ≤ 1 := by linarith [(box_in ht.2.le).2]
  have hk : tilt η X y (layer x y) ≤ tilt η x y (layer x y) := by
    rcases le_total (layer x y) 0.4 with h|h
    · rw [tilt_off _ _ _ h,tilt_off _ _ _ h]
    rw [centre_after k (by linarith : 0.35 ≤ layer x y),sub_zero,sub_zero] at hl
    unfold tilt pitch
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith [square_step hl]) hp.le)
      (mul_nonneg he.1.le (b5 _).1)) _
  have hd := depth_pos he (by norm_num : (0:ℝ) ∈ Icc 0 1) ht
  apply sameY hr hX
  rw [chart_raw _ _ _ _ ht.2.le,chart_raw _ _ _ _ (hh.le.trans ht.2.le),hh,raw,raw,
    high_same η (mark u X) (mark u x) ht.1.le,heq,heq]
  apply sub_lt_sub_left
  exact (mul_le_mul_of_nonneg_left hk (mul_nonneg (opening_range ..).1 hd.le)).trans_lt
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right ho hd) (tilt_pos he hxt hyt _))

theorem contour_move (he : Small η) (k b u) (ht : layer x y ∈ Ioo (0.4:ℝ) 0.5)
    (hw : openCost k x y (layer x y) = 1) :
    Higher (chart k b η u) x y := by
  intro r hr
  obtain ⟨X,Y,hX,hY,hh,hp⟩ := contour hr ht hw
  have ⟨ha,hb⟩ := box_in (hh.le.trans ht.2.le)
  have hx : X ∈ strip := ⟨by linarith [(abs_le.mp ha).1],by linarith [(abs_le.mp ha).2]⟩
  have hl : 0.1 < layer x y := by linarith [ht.1]
  have hh' := tilt_pos he hx (by linarith : |Y| ≤ 1) (layer x y)
  have hv : 0 < r5 (layer x y) := smoothTransition.pos_of_pos (div_pos
    (sub_pos.mpr ht.1) (by norm_num))
  have hT : tilt η X Y (layer x y) < tilt η x y (layer x y) :=
    sub_lt_sub_left (mul_lt_mul_of_pos_left hp (mul_pos he.1 hv)) _
  have hd := depth_pos he (lift_range b x y) ⟨hl,ht.2⟩
  have hE : depth η (lift b X Y) (layer x y) = depth η (lift b x y) (layer x y) := by
    rw [depth_finish _ _ ht.1.le,depth_finish _ _ ht.1.le]
  refine ⟨X,Y,hX,hY,?_⟩
  rw [chart_raw _ _ _ _ ht.2.le,chart_raw _ _ _ _ (hh.le.trans ht.2.le),hh,raw,raw,
    high_same η (mark u X) (mark u x) hl.le,hw,one_mul,hE]
  exact sub_lt_sub_left ((mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left hd.le (opening_range ..).2) hh'.le).trans_lt
    (mul_lt_mul_of_pos_left hT hd)) _

end Climb.Ring
