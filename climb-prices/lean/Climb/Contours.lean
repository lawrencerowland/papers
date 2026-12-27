import Climb.Moves
import Climb.Charts
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
namespace Climb.Ring


variable {x y t η u : ℝ} {i b : Bool} {k : ℕ}

variable {X Y r : ℝ}

theorem square_step (h : |x| < |X|) : x^2 < X^2 := by
  nlinarith [sq_abs x,sq_abs X,abs_nonneg x]
theorem pitch_inside (hx : |x| ≤ 1.6) : 0 < 1-x^2/8 := by
  nlinarith [(abs_le.mp hx).1,(abs_le.mp hx).2]

theorem contour_front (hr : 0 < r) (hx : 1.2 < |x|) (h : layer x y ≤ 0.5)
    (hy : 0 ≤ y) :
    ∃ X Y, |X-x| < r ∧ |Y-y| < r ∧ layer X Y = layer x y ∧ pitch x y < pitch X Y := by
  obtain ⟨hx',hy'⟩ := box_in h
  obtain ⟨z,hz,hz'⟩ := up_near hr (show y < 1 by linarith [(abs_le.mp hy').2])
  have hz₁ : |y| < |z| := by rw [abs_of_nonneg hy];linarith [hz.1,le_abs_self z]
  have hz₂ : |z| ≤ 1 := abs_le.mpr ⟨by linarith [hz.1],hz.2.le⟩
  have H : ∀ᶠ u in 𝓝 x, layer x y < layer u z :=
    (side_horizontal z).continuousAt.eventually (lt_mem_nhds
      (layer_step_y (by linarith : |x| < 2) hz₂ hz₁))
  obtain ⟨s,hs,hs',hs''⟩ := within_real H hr
  obtain ⟨X,hX,hX',hl,_⟩ := shrink_near hs (by norm_num) hx
  have hh := layer_step_x (by linarith : |y| < 1) hX'.le (by linarith) hl
  obtain ⟨Y,hY,he⟩ := intermediate_value_Ioo hz.1.le (side_vertical X).continuousOn
    (show layer x y ∈ Ioo (layer X y) (layer X z) from ⟨hh,hs'' _ hX⟩)
  refine ⟨X,Y,hX.trans_le hs',abs_lt.mpr ⟨by linarith [hY.1],by
    linarith [hY.2,(abs_lt.mp hz').2]⟩,he,?_⟩
  unfold pitch
  exact (mul_le_mul_of_nonneg_left (by linarith [square_step hl] :
    1-x^2/8 ≤ 1-X^2/8) hy).trans_lt
      (mul_lt_mul_of_pos_right hY.1 (pitch_inside (hl.le.trans hx')))

theorem contour_back (hr : 0 < r) (hx : 1.2 ≤ |x|) (h : layer x y ≤ 0.5)
    (hy : y < 0) :
    ∃ X Y, |X-x| < r ∧ |Y-y| < r ∧ layer X Y = layer x y ∧ pitch x y < pitch X Y := by
  obtain ⟨hx',hy'⟩ := box_in h
  obtain ⟨z,hz,hz'⟩ := up_near hr hy
  have hz₁ : |z| < |y| := by rw [abs_of_neg hy,abs_of_neg hz.2];linarith [hz.1]
  have H : ∀ᶠ u in 𝓝 x, layer u z < layer x y :=
    (side_horizontal z).continuousAt.eventually (gt_mem_nhds
      (layer_step_y (by linarith : |x| < 2) (by linarith : |y| ≤ 1) hz₁))
  obtain ⟨s,hs,hs',hs''⟩ := within_real H hr
  obtain ⟨X,hX,hl,hX',_⟩ := expand_near hs (by linarith : |x| < 2)
  have hh := layer_step_x (by linarith : |y| < 1) hx hX'.le hl
  obtain ⟨Y,hY,he⟩ := intermediate_value_Ioo' hz.1.le (side_vertical X).continuousOn
    (show layer x y ∈ Ioo (layer X z) (layer X y) from ⟨hs'' _ hX,hh⟩)
  refine ⟨X,Y,hX.trans_le hs',abs_lt.mpr ⟨by linarith [hY.1],by
    linarith [hY.2,(abs_lt.mp hz').2]⟩,he,?_⟩
  unfold pitch
  exact (mul_lt_mul_of_pos_right hY.1 (pitch_inside hx')).trans_le
    (mul_le_mul_of_nonpos_left (by linarith [square_step hl]) (hY.2.trans hz.2).le)

theorem contour (hr : 0 < r) (h : layer x y ∈ Ioo (0.4:ℝ) 0.5)
    (hw : openCost k x y (layer x y) = 1) :
    ∃ X Y, |X-x| < r ∧ |Y-y| < r ∧ layer X Y = layer x y ∧ pitch x y < pitch X Y := by
  have hh : 0.1 ≤ layer x y := by linarith [h.1]
  rcases le_or_gt 0 y with hy|hy
  · rcases le_or_gt |x| 1.2 with hx|hx
    · have hv := layer_start hx hh
      rw [abs_of_nonneg hy] at hv
      have hx₀ : 0 < |x| := abs_pos.mpr (by
        intro he
        have ha := centre_after k (by linarith [h.1] : 0.35 ≤ layer x y)
        have h₁ := free k (layer x y) hv.le
        rw [ha,← he] at h₁
        linarith)
      obtain ⟨X,hX,_,hl,_⟩ := shrink_near hr le_rfl hx₀
      refine ⟨X,y,hX,by simpa using hr,by rw [layer_mid hx,layer_mid (hl.le.trans hx)],?_⟩
      exact mul_lt_mul_of_pos_left (by linarith [square_step hl]) (by linarith : 0 < y)
    exact contour_front hr hx h.2.le hy
  rcases lt_or_ge |x| 1.2 with hx|hx
  · obtain ⟨X,hX,hl,hX',_⟩ := expand_near hr hx
    refine ⟨X,y,hX,by simpa using hr,by rw [layer_mid hx.le,layer_mid hX'.le],?_⟩
    exact mul_lt_mul_of_neg_left (by linarith [square_step hl]) hy
  exact contour_back hr hx h.2.le hy

end Climb.Ring
