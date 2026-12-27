import Climb.Shelf
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
namespace Climb.Ring


variable {x y t η u : ℝ} {i b : Bool} {k : ℕ}

theorem high_improves (he : Small η) (hu : |u| ≤ 1) (k b) {X Y : ℝ}
    (hx : |x| < 2) (hy : |y| ≤ 1)
    (hh : -1 < y)
    (h : layer x y ≤ 0.1 ∨ 0.5 ≤ layer x y)
    (h' : layer X Y ≤ 0.1 ∨ 0.5 ≤ layer X Y)
    (hedge : edge x * edge (y-1) ≤ edge X * edge (Y-1))
    (hg : high η (mark u x) (layer x y) < high η (mark u X) (layer X Y)) :
    chart k b η u x y < chart k b η u X Y := by
  have hi := abs_lt.mp hx
  have hx' : x ∈ strip := ⟨hi.1.le,hi.2.le⟩
  have hm : 0 < edge x * edge (y-1) := by
    exact mul_pos (edge_pos hi) (edge_pos ⟨by linarith,by linarith [(abs_le.mp hy).2]⟩)
  rw [chart,chart,zone_free k b η u x y h,zone_free k b η u X Y h']
  exact (mul_lt_mul_of_pos_left hg hm).trans_le (mul_le_mul_of_nonneg_right hedge
    (by linarith [(high_range he (mark_range hu hx') (layer x y)).1]))

theorem outer_move (he : Small η) (hu : |u| ≤ 1) (k b)
    (hx : |x| < 2) (hy : |y| ≤ 1) (hy' : -1 < y) (h : 0.5 < layer x y) :
    Higher (chart k b η u) x y := by
  intro r hr
  obtain ⟨X,Y,hX,hY,hl,_,_,hh⟩ := inward hr hx hy h (by linarith)
  refine ⟨X,Y,hX,hY,high_improves he hu k b hx hy hy' (.inr h.le) (.inr hl.1.le) hh ?_⟩
  rw [high_same η (mark u x) 0 (by linarith : 0.1 ≤ layer x y),
    high_same η (mark u X) 0 (by linarith [hl.1] : 0.1 ≤ layer X Y)]
  exact high_anti he (by norm_num : (0:ℝ) ∈ Ico 0 1) (layer_range ..) (layer_range ..) hl.2

theorem inner_side (he : Small η) (hu : |u| ≤ 1) (k b)
    (hx : |x| < 2) (hy : |y| ≤ 1) (hy' : -1 < y) (h : layer x y ≤ 0.1) (hn : y ≠ 0) :
    Higher (chart k b η u) x y := by
  intro r hr
  obtain ⟨Y,hY,_,hl,_,hs⟩ := shrink_near hr le_rfl (abs_pos.mpr hn)
  have ht := layer_step_y hx hy hl
  apply sameX hr hY
  exact high_improves he hu k b hx hy hy' (.inl h) (.inl (ht.le.trans h))
    (mul_le_mul_of_nonneg_left (move_edges hy hl.le hs) (edge_nn _))
    (high_anti he (mark_range hu (abs_le.mp hx.le)) (layer_range ..) (layer_range ..) ht)

theorem inner_row (he : Small η) (hu : |u| ≤ 1) (k b) (hx : |x| < 2)
    (h : layer x 0 ≤ 0.1) (hn : x ≠ u) : Higher (chart k b η u) x 0 := by
  intro r hr
  obtain ⟨X,hX,hl,hl₁,hl₂⟩ := closer hn hr
  have hm : mark u X < mark u x := by
    unfold mark
    linarith [square_step hl]
  have h₀ := abs_le.mp hu
  have h₁ : |X| ≤ 1.2 ∨ |X| < |x| := by
    rcases hn.lt_or_gt with h|h
    · obtain ⟨ha,hb⟩ := hl₁ h
      rcases le_or_gt (-1.2) X with he|he
      · exact .inl (abs_le.mpr ⟨he,by linarith [h₀.2]⟩)
      right;rw [abs_of_neg (by linarith : X < 0)];linarith [neg_le_abs x]
    obtain ⟨ha,hb⟩ := hl₂ h
    rcases le_or_gt X 1.2 with he|he
    · exact .inl (abs_le.mpr ⟨by linarith [h₀.1],he⟩)
    right;rw [abs_of_pos (by linarith : 0 < X)];linarith [le_abs_self x]
  have h₂ : edge x ≤ edge X := by
    rcases h₁ with h₁|h₁
    · rw [edge_one (by linarith : |X| ≤ 1.6)]
      exact edge_le x
    exact edge_anti h₁.le
  have h₃ : layer X 0 = 0 ∨ layer X 0 < layer x 0 := by
    by_cases hb : |X| ≤ 1.2
    · left;rw [layer_mid hb,long_zero]
    exact Or.inr (layer_step_x (by norm_num) (le_of_not_ge hb) hx.le (h₁.resolve_left hb))
  apply sameY hr hX
  have hk := (layer_range x 0).1
  apply high_improves he hu k b hx (by norm_num) (by norm_num) (.inl h)
    (.inl (by rcases h₃ with h₃|h₃ <;> linarith)) (mul_le_mul_of_nonneg_right h₂ (edge_nn _))
  rcases hk.eq_or_lt with heq|hp
  · have hX' : layer X 0 = 0 := h₃.resolve_right (by linarith [(layer_range X 0).1])
    rw [hX',← heq]
    exact high_mono_mark he rfl hm
  have hs : layer X 0 < layer x 0 := h₃.elim (fun hh => hh.trans_lt hp) id
  exact (high_anti he (mark_range hu (abs_le.mp hx.le)) (layer_range ..) (layer_range ..) hs).trans_le
    (high_weak_mark he hm.le _)

theorem on_chart (he : Small η) (hu : |u| ≤ 1) (k b)
    (hx : |x| < 2) (hy : |y| ≤ 1) (hy' : -1 < y)
    (hn : ¬ (x = u ∧ y = 0)) : Higher (chart k b η u) x y := by
  rcases lt_trichotomy (layer x y) 0.5 with h|h|h
  · rcases le_or_gt (layer x y) 0.1 with h'|h'
    · by_cases hz : y = 0
      · subst y
        exact inner_row he hu k b hx h' (fun hh => hn ⟨hh,rfl⟩)
      exact inner_side he hu k b hx hy hy' h' hz
    exact ring_move he k b u ⟨h',h⟩
  · exact lip_move he k b u h
  exact outer_move he hu k b hx hy hy' h

end Climb.Ring
