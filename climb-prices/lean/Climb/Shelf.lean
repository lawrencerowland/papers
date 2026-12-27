import Climb.Lip
import Climb.Opening
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
namespace Climb.Ring


variable {x y t η u : ℝ} {i b : Bool} {k : ℕ}

theorem at_floor (k b u η) (ht : layer x y ≤ 0.4)
    (hw : openCost k x y (layer x y) = 1) :
    chart k b η u x y = high η (mark u x) (layer x y) - depth η (lift b x y) (layer x y) := by
  rw [chart_raw _ _ _ _ (by linarith : layer x y ≤ 0.5),raw,hw,one_mul,tilt_off _ _ _ ht,mul_one]

theorem above_floor (he : Small η) (k b u) (ht : layer x y ≤ 0.4) :
    high η (mark u x) (layer x y) - depth η (lift b x y) (layer x y) ≤ chart k b η u x y := by
  rw [chart_raw _ _ _ _ (by linarith : layer x y ≤ 0.5),raw,tilt_off _ _ _ ht,mul_one]
  exact sub_le_sub_left (mul_le_of_le_one_left (depth_range he (lift_range ..) _).1
    (opening_range ..).2) _

theorem shelf_in (he : Small η) (k b u) (ht : layer x y ∈ Ioc (0.1:ℝ) 0.35)
    (hw : openCost k x y (layer x y) = 1) : Higher (chart k b η u) x y := by
  intro r hr
  have ⟨hx,hy⟩ := box_in (show layer x y ≤ 0.5 by linarith [ht.2])
  obtain ⟨X,Y,hX,hY,hl,hx',hy',_⟩ := inward hr (by linarith : |x| < 2)
    (by linarith : |y| ≤ 1) ht.1 (by linarith [ht.1])
  refine ⟨X,Y,hX,hY,?_⟩
  rw [at_floor _ _ _ _ (by linarith [ht.2]) hw]
  refine lt_of_lt_of_le ?_ (above_floor he k b u (by linarith [hl.2,ht.2] : layer X Y ≤ 0.4))
  rw [lift_fixed b ht.1.le hl.1.le hx' hy',high_same η (mark u X) 0 hl.1.le,
    high_same η (mark u x) 0 ht.1.le]
  exact Climb.trench_sub (high_anti he (by norm_num : (0:ℝ) ∈ Ico 0 1)
    (layer_range ..) (layer_range ..) hl.2) (depth_mono he (lift_range ..)
      ⟨(layer_range ..).1,hl.2.le.trans ht.2⟩ ⟨(layer_range ..).1,ht.2⟩ hl.2.le)

theorem shelf_out (he : Small η) (k b u) (ht : layer x y ∈ Ioo (0.35:ℝ) 0.4)
    (hw : openCost k x y (layer x y) = 1) : Higher (chart k b η u) x y := by
  intro r hr
  obtain ⟨X,Y,hX,hY,hl,hx',hy'⟩ := outward hr ht.2 (by linarith [ht.2]) (by linarith [ht.1])
  refine ⟨X,Y,hX,hY,?_⟩
  rw [at_floor _ _ _ _ ht.2.le hw]
  refine lt_of_lt_of_le ?_ (above_floor he k b u hl.2.le)
  have h₁ : layer x y ∈ Icc (0.35:ℝ) 0.4 := ⟨ht.1.le,ht.2.le⟩
  have h₂ : layer X Y ∈ Icc (0.35:ℝ) 0.4 := ⟨ht.1.le.trans hl.1.le,hl.2.le⟩
  have hh := up4 h₁ h₂ hl.1
  rw [lift_fixed b (by linarith [ht.1] : 0.1 ≤ layer x y)
      (by linarith [h₂.1] : 0.1 ≤ layer X Y) hx' hy',level4 _ _ h₁,level4 _ _ h₂,
    depth_shift _ _ ⟨by linarith [h₁.1],h₁.2⟩,depth_shift _ _ ⟨by linarith [h₂.1],h₂.2⟩,
    h2 (by linarith [h₁.1] : 0.25 ≤ layer x y),h2 (by linarith [h₂.1] : 0.25 ≤ layer X Y)]
  linarith [mul_lt_mul_of_pos_left hh (mul_pos he.1
    (show 0 < 149-100*lift b x y by linarith [(lift_range b x y).2]))]

theorem changeover (he : Small η) (k b u) (ht : layer x y = 0.4)
    (hw : openCost k x y (layer x y) = 1) : Higher (chart k b η u) x y := by
  intro r hr
  obtain ⟨X,Y,hX,hY,hl,_⟩ := outward hr (show layer x y < 0.5 by linarith)
    (by linarith) (by linarith)
  rw [ht] at hl
  refine ⟨X,Y,hX,hY,?_⟩
  rw [at_floor _ _ _ _ ht.le hw,ht,level5 _ _ (by norm_num),depth_finish _ _ le_rfl,l5 le_rfl]
  linarith [finish_gain he k b u (show layer X Y ∈ Ioc (0.4:ℝ) 0.5 from ⟨hl.1,hl.2.le⟩)]

theorem ring_move (he : Small η) (k b u) (ht : layer x y ∈ Ioo (0.1:ℝ) 0.5) :
    Higher (chart k b η u) x y := by
  by_cases h : openCost k x y (layer x y) = 1
  · rcases le_or_gt (layer x y) 0.35 with h₁|h₁
    · exact shelf_in he k b u ⟨ht.1,h₁⟩ h
    rcases lt_trichotomy (layer x y) 0.4 with h₂|h₂|h₂
    · exact shelf_out he k b u ⟨h₁,h₂⟩ h
    · exact changeover he k b u h₂ h
    exact contour_move he k b u ⟨h₂,ht.2⟩ h
  by_cases hn : x = centre k (layer x y)
  · obtain ⟨hy,_,hx⟩ := in_gap h
    rw [layer_mid hx.le] at hn ht
    rw [hn]
    exact gap_line he k b u hy ⟨ht.1,ht.2.le⟩
  exact gap_move he k b u ht h hn

end Climb.Ring
