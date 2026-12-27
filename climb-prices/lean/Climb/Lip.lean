import Climb.Radial
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
namespace Climb.Ring


variable {x y t η u : ℝ} {i b : Bool} {k : ℕ}

theorem finish_floor (he : Small η) (k b u) (ht : layer x y ∈ Icc (0.4:ℝ) 0.5) :
    800 - η*(5+r5 (layer x y)) -
      (12-100*η)*(1-r5 (layer x y))^2 * (1 + η*r5 (layer x y)) ≤
        chart k b η u x y := by
  have ⟨hx,hy⟩ := box_in ht.2
  have hu : x ∈ strip := ⟨by linarith [(abs_le.mp hx).1],by linarith [(abs_le.mp hx).2]⟩
  have hv : |y| ≤ 1 := by linarith
  have hd := (depth_range he (lift_range b x y) (layer x y)).1
  have hh : tilt η x y (layer x y) ≤ 1 + η*r5 (layer x y) := by
    unfold tilt
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp (pitch_range hu hv)).1
      (mul_nonneg he.1.le (b5 (layer x y)).1)]
  rw [chart_raw _ _ _ _ ht.2,raw,level5 _ _ ht,← depth_finish η (lift b x y) ht.1]
  exact sub_le_sub_left (mul_le_mul (mul_le_of_le_one_left hd (opening_range ..).2)
    hh (tilt_pos he hu hv _).le hd) _

theorem finish_gain (he : Small η) (k b u) (ht : layer x y ∈ Ioc (0.4:ℝ) 0.5) :
    800 - η*5 - (12-100*η) < chart k b η u x y := by
  refine lt_of_lt_of_le ?_ (finish_floor he k b u ⟨ht.1.le,ht.2⟩)
  have hv : 0 < r5 (layer x y) := smoothTransition.pos_of_pos (div_pos
    (sub_pos.mpr ht.1) (by norm_num))
  have hb := (b5 (layer x y)).2
  generalize r5 (layer x y) = z at *
  have h : (1-z)^2 * (1+η*z) ≤ 1-z + η*z := by
    have ha : (1-z)^2 ≤ 1-z := by nlinarith
    linarith [mul_le_of_le_one_left (mul_nonneg he.1.le hv.le) (show (1-z)^2 ≤ 1 by linarith)]
  have hh := mul_le_mul_of_nonneg_left h (by linarith [he.2] : 0 ≤ 12-100*η)
  have ht' : η*z ≤ 0.0001*z := mul_le_mul_of_nonneg_right he.2 hv.le
  linarith [mul_nonneg he.1.le (mul_nonneg he.1.le hv.le)]

theorem lip_gain (he : Small η) (k b u) (ht : layer x y ∈ Ico (0.4:ℝ) 0.5)
    (hz : 1-η/30 < r5 (layer x y)) :
    800-6*η < chart k b η u x y := by
  refine lt_of_lt_of_le ?_ (finish_floor he k b u ⟨ht.1,ht.2.le⟩)
  have hv : r5 (layer x y) < 1 := smoothTransition.lt_one_of_lt_one
    ((div_lt_iff₀ (by norm_num : (0:ℝ) < 0.5-0.4)).mpr (by linarith [ht.2]))
  have hb := (b5 (layer x y)).1
  generalize r5 (layer x y) = z at *
  have hm : (12-100*η)*(1+η*z) < 30 := by
    have hh := mul_nonneg he.1.le hb
    nlinarith [he.1,he.2,mul_le_of_le_one_right he.1.le hv.le,
      mul_nonneg he.1.le hh]
  have h := mul_lt_mul_of_pos_right (show (12-100*η)*(1+η*z)*(1-z) < η by
    linarith [mul_lt_mul_of_pos_right hm (sub_pos.mpr hv)]) (sub_pos.mpr hv)
  linarith

theorem lip_move (he : Small η) (k b u) (ht : layer x y = 0.5) :
    Higher (chart k b η u) x y := by
  intro r hr
  have ⟨hx,hy⟩ := box_in ht.le
  have hc : ∀ᶠ v in 𝓝 (0.5:ℝ), 0.4 < v ∧ 1-η/30 < r5 v := by
    refine (lt_mem_nhds (by norm_num : (0.4:ℝ) < 0.5)).and
      (r5_smooth.continuous.continuousAt.eventually (lt_mem_nhds ?_))
    rw [h5 le_rfl]
    linarith [he.1]
  obtain ⟨s,hs,_,hh⟩ := within_real hc hr
  obtain ⟨X,Y,hX,hY,hL,_⟩ := inward hr (by linarith : |x| < 2) (by linarith : |y| ≤ 1)
    (by linarith : 0.5-s < layer x y) (by linarith)
  rw [ht] at hL
  obtain ⟨hl,hz⟩ := hh (layer X Y) (abs_lt.mpr ⟨by linarith [hL.1],by linarith [hL.2]⟩)
  exact ⟨X,Y,hX,hY,(at_screen k b η u ht).trans_lt (lip_gain he k b u ⟨hl.le,hL.2⟩ hz)⟩

end Climb.Ring
