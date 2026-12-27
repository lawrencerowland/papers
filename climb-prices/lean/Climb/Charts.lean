import Climb.Positions
import Climb.Gaps
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
namespace Climb.Ring


variable {x y t η u : ℝ} {i b : Bool} {k : ℕ}

theorem zone_free (k b η u x y) (h : layer x y ≤ 0.1 ∨ 0.5 ≤ layer x y) :
    zone k b η u x y = high η (mark u x) (layer x y) := by
  rcases h with h|h
  · simp only [zone,raw,depth_left _ _ h,mul_zero,zero_mul,sub_zero]
  simp only [zone,raw,depth_right _ _ h,mul_zero,zero_mul,sub_zero]

theorem at_edge (k b η u x) (hy : 1 ≤ |y|) : zone k b η u x y = 400 := by
  rw [zone_free _ _ _ _ _ _ (Or.inr (by rw [layer_end x hy];norm_num)),
    layer_end x hy,high_valley]

theorem south (k η i x) (hy : y ≤ 0) :
    land k η i (x,y) = chart k (!i) η (-1) x (1+y) := by
  have h : 1 ≤ |1-y| := le_trans (by linarith : 1 ≤ 1-y) (le_abs_self _)
  simp only [land,chart,at_edge _ _ _ _ _ h,add_sub_cancel_right,add_sub_cancel_left]

theorem north (k η i x) (hy : 0 ≤ y) :
    land k η i (x,y) = chart 0 i η 1 x (1-y) := by
  have h : 1 ≤ |1+y| := le_trans (by linarith : 1 ≤ 1+y) (le_abs_self _)
  simp only [land,chart,at_edge _ _ _ _ _ h,show 1-y-1 = -y by ring,edge_even]
  ring

theorem at_south (k η i x) (hy : y ≤ 1) :
    land k η i (x,y-1) = chart k (!i) η (-1) x y := by
  rw [south _ _ _ _ (by linarith : y-1 ≤ 0),show 1+(y-1) = y by ring]

theorem at_north (k η i x) (hy : y ≤ 1) :
    land k η i (x,1-y) = chart 0 i η 1 x y := by
  rw [north _ _ _ _ (by linarith : 0 ≤ 1-y),sub_sub_cancel]

theorem chart_raw (k b η u) (h : layer x y ≤ 0.5) :
    chart k b η u x y = raw k b η u x y (layer x y) := by
  rw [chart,clear_edges h,one_mul,zone]

theorem chart_free (k b η u) (hx : |x| ≤ 1.6) (hy : |y-1| ≤ 1.6)
    (h : layer x y ≤ 0.1 ∨ 0.5 ≤ layer x y) :
    chart k b η u x y = high η (mark u x) (layer x y) := by
  rw [chart,edge_one hx,edge_one hy,one_mul,one_mul,zone_free _ _ _ _ _ _ h]

theorem at_screen (k b η u) (h : layer x y = 0.5) :
    chart k b η u x y = 800-6*η := by
  rw [chart,clear_edges h.le,one_mul,zone_free _ _ _ _ _ _ (.inr h.ge),h,high_screen]

theorem at_pass (k b η u x) : chart k b η u x 1 = edge x * 400 := by
  rw [chart,at_edge _ _ _ _ _ (by norm_num : 1 ≤ |(1:ℝ)|),edge_one (x := 1-1) (by norm_num),mul_one]

theorem valley_height (k η i x) : land k η i (x,0) = edge x * 400 := by
  rw [south _ _ _ _ le_rfl,add_zero,at_pass]

theorem chart_axis (k b η u) (hx : |x| ≤ 1.2) :
    chart k b η u x 0 = 800 - η*mark u x := by
  rw [chart_free _ _ _ _ (by linarith) (by norm_num) (.inl (by rw [layer_mid hx,long_zero];norm_num)),
    layer_mid hx,long_zero,high_top]

theorem peak_left (k η i) : land k η i (-1,-1) = 800 := by
  rw [south _ _ _ _ (by norm_num : (-1:ℝ) ≤ 0),add_neg_cancel,
    chart_axis _ _ _ _ (by norm_num)]
  simp [mark]

theorem peak_right (k η i) : land k η i (1,1) = 800 := by
  rw [north _ _ _ _ (by norm_num : (0:ℝ) ≤ 1),sub_self,chart_axis _ _ _ _ (by norm_num)]
  simp [mark]

theorem raw_bounds (k b) (he : Small η) (hu : |u| ≤ 1) (hx : x ∈ strip) (hy : |y| ≤ 1)
    (t : ℝ) : 0 < raw k b η u x y t ∧ raw k b η u x y t ≤ 800 := by
  have ⟨hg,hg'⟩ := high_range he (mark_range hu hx) t
  have ⟨hd,hd'⟩ := depth_range he (lift_range b x y) t
  have ⟨ho,ho'⟩ := opening_range k x y t
  have ht := tilt_pos he hx hy t
  have hp := mul_nonneg ho hd
  have h₁ := mul_le_of_le_one_left hd ho'
  have h₂ := mul_le_mul_of_nonneg_right (h₁.trans (hd'.trans (by linarith [he.2] : 12+50*η ≤ 13))) ht.le
  unfold raw
  constructor
  · linarith [(tilt_range he hx hy t).2,he.2]
  exact (sub_le_self _ (mul_nonneg hp ht.le)).trans hg'

theorem chart_bounds (k b) (he : Small η) (hu : |u| ≤ 1) (hx : x ∈ Ioo (-2:ℝ) 2)
    (hy : y ∈ Ioo (-1:ℝ) 1) : 0 < chart k b η u x y ∧ chart k b η u x y ≤ 800 := by
  have hh := raw_bounds k b he hu (Ioo_subset_Icc_self hx) (abs_lt.mpr hy).le (layer x y)
  have hz := edge_pos (show y-1 ∈ Ioo (-2:ℝ) 2 from ⟨by linarith [hy.1],by linarith [hy.2]⟩)
  exact ⟨mul_pos (mul_pos (edge_pos hx) hz) hh.1,
    (mul_le_of_le_one_left hh.1.le (mul_le_one₀ (edge_le x) hz.le (edge_le _))).trans hh.2⟩

theorem rim (k η i) {p : Plane} (hp : p ∈ frame) (hh : p ∉ Sard.inner) :
    land k η i p = 0 := by
  obtain ⟨x,y⟩ := p
  rw [← square_eq] at hp
  change x ∈ strip ∧ y ∈ strip at hp
  have h : (x = -2 ∨ x = 2) ∨ (y = -2 ∨ y = 2) := by
    by_contra! hn
    exact hh ⟨⟨lt_of_le_of_ne hp.1.1 hn.1.1.symm,lt_of_le_of_ne hp.1.2 hn.1.2⟩,
      lt_of_le_of_ne hp.2.1 hn.2.1.symm,lt_of_le_of_ne hp.2.2 hn.2.2⟩
  rcases h with h|h
  · simp only [land,edge_zero h,zero_mul]
  simp only [land,edge_zero h,mul_zero,zero_mul]

theorem inside (k i) (he : Small η) {p : Plane} (hp : p ∈ Sard.inner) :
    0 < land k η i p ∧ land k η i p ≤ 800 := by
  obtain ⟨x,y⟩ := p
  have hx : x ∈ Ioo (-2:ℝ) 2 := hp.1
  have hy : y ∈ Ioo (-2:ℝ) 2 := hp.2
  rcases lt_trichotomy y 0 with h|h|h
  · rw [south _ _ _ _ h.le]
    exact chart_bounds _ _ he okN hx ⟨by linarith [hy.1],by linarith⟩
  · subst y
    rw [valley_height]
    exact ⟨mul_pos (edge_pos hx) (by norm_num),by linarith [edge_le x]⟩
  rw [north _ _ _ _ h.le]
  exact chart_bounds _ _ he okP hx ⟨by linarith [hy.2],by linarith⟩

end Climb.Ring
