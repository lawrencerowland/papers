import Climb.Contours
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
namespace Climb.Ring


variable {x y t η u : ℝ} {i b : Bool} {k : ℕ}

variable {X Y r a : ℝ}

theorem move_edges (hy : |y| ≤ 1) (hv : |Y| ≤ |y|) (hs : 0 ≤ y → 0 ≤ Y) :
    edge (y-1) ≤ edge (Y-1) := by
  rcases le_or_gt 0 y with h|h
  · rw [edge_one (show |y-1| ≤ 1.6 from abs_le.mpr
      ⟨by linarith,by linarith [le_abs_self y]⟩),
      edge_one (show |Y-1| ≤ 1.6 from abs_le.mpr ⟨by linarith [hs h],by linarith [le_abs_self Y]⟩)]
  apply edge_anti
  rw [abs_of_nonpos (by linarith : y-1 ≤ 0),abs_le]
  rw [abs_of_neg h] at hv
  constructor <;> linarith [le_abs_self Y,neg_le_abs Y]

theorem inward (hr : 0 < r) (hx : |x| < 2) (hy : |y| ≤ 1) (ha : a < layer x y)
    (hp : 0 < layer x y) :
    ∃ X Y, |X-x| < r ∧ |Y-y| < r ∧ layer X Y ∈ Ioo a (layer x y) ∧
      (X = x ∨ 1.2 < |X| ∧ 1.2 < |x|) ∧ (0 ≤ y ↔ 0 ≤ Y) ∧
      edge x * edge (y-1) ≤ edge X * edge (Y-1) := by
  by_cases hz : y = 0
  · subst y
    have h : 1.2 < |x| := lt_of_not_ge (fun h => by rw [layer_mid h,long_zero] at hp; exact lt_irrefl _ hp)
    have hf : ∀ᶠ z in 𝓝 x, a < layer z 0 :=
      (side_horizontal 0).continuousAt.eventually (lt_mem_nhds ha)
    obtain ⟨s,hs,hs',hh⟩ := within_real hf hr
    obtain ⟨X,hX,hl,hu,_⟩ := shrink_near hs (by norm_num) h
    exact ⟨X,0,hX.trans_le hs',by simpa using hr,
      ⟨hh X hX,layer_step_x (by norm_num) hl.le hx.le hu⟩,
      Or.inr ⟨hl,h⟩,Iff.rfl,mul_le_mul_of_nonneg_right (edge_anti hu.le) (edge_nn _)⟩
  have hf : ∀ᶠ z in 𝓝 y, a < layer x z :=
    (side_vertical x).continuousAt.eventually (lt_mem_nhds ha)
  obtain ⟨s,hs,hs',hh⟩ := within_real hf hr
  obtain ⟨Y,hY,hn,hl,hsn,hsp⟩ := shrink_near hs le_rfl (abs_pos.mpr hz)
  have he : 0 ≤ y ↔ 0 ≤ Y := ⟨hsp,fun hk => le_of_not_gt (fun hn' =>
    (abs_pos.mp hn) (le_antisymm (hsn hn'.le) hk))⟩
  exact ⟨x,Y,by simpa using hr,hY.trans_le hs',
    ⟨hh Y hY,layer_step_y hx hy hl⟩,Or.inl rfl,he,
    mul_le_mul_of_nonneg_left (move_edges hy hl.le hsp) (edge_nn _)⟩

theorem outward (hr : 0 < r) (ha : layer x y < a) (hu : layer x y ≤ 0.5)
    (hp : 0 < layer x y) :
    ∃ X Y, |X-x| < r ∧ |Y-y| < r ∧ layer X Y ∈ Ioo (layer x y) a ∧
      (X = x ∨ 1.2 < |X| ∧ 1.2 < |x|) ∧ (0 ≤ y ↔ 0 ≤ Y) := by
  have ⟨hx,hy⟩ := box_in hu
  by_cases hz : y = 0
  · subst y
    have h : 1.2 < |x| := lt_of_not_ge (fun h => by rw [layer_mid h,long_zero] at hp; exact lt_irrefl _ hp)
    have hf : ∀ᶠ z in 𝓝 x, layer z 0 < a :=
      (side_horizontal 0).continuousAt.eventually (gt_mem_nhds ha)
    obtain ⟨s,hs,hs',hh⟩ := within_real hf hr
    obtain ⟨X,hX,hl,hu',_⟩ := expand_near hs (show |x| < 2 by linarith)
    exact ⟨X,0,hX.trans_le hs',by simpa using hr,
      ⟨layer_step_x (by norm_num) h.le hu'.le hl,hh X hX⟩,Or.inr ⟨h.trans hl,h⟩,Iff.rfl⟩
  have hf : ∀ᶠ z in 𝓝 y, layer x z < a :=
    (side_vertical x).continuousAt.eventually (gt_mem_nhds ha)
  obtain ⟨s,hs,hs',hh⟩ := within_real hf hr
  obtain ⟨Y,hY,hl,hn,hsn,hsp⟩ := expand_near hs (show |y| < 1 by linarith)
  have he : 0 ≤ y ↔ 0 ≤ Y := ⟨fun h => (hsp h).le,fun hk => le_of_not_gt
    (fun hn' => (hsn hn').not_ge hk)⟩
  exact ⟨x,Y,by simpa using hr,hY.trans_le hs',
    ⟨layer_step_y (by linarith) hn.le hl,hh Y hY⟩,Or.inl rfl,he⟩

theorem lift_off (b : Bool) (h : 0.05 ≤ |x|) (y : ℝ) : lift b x y = 0 := by
  simp [lift,bump_off h]
theorem lift_front (b : Bool) (x : ℝ) (h : 0 ≤ y) : lift b x y = 0 := by
  simp [lift,window_left (neg_nonpos.mpr h)]
theorem lift_fixed (b : Bool) (h : 0.1 ≤ layer x y) (h' : 0.1 ≤ layer X Y)
    (hx : X = x ∨ 1.2 < |X| ∧ 1.2 < |x|) (hy : 0 ≤ y ↔ 0 ≤ Y) :
    lift b X Y = lift b x y := by
  by_cases hv : 0 ≤ y
  · rw [lift_front _ _ hv,lift_front _ _ (hy.mp hv)]
  rcases hx with hxe|⟨hl,hu⟩
  · subst x
    rcases le_total |X| 1.2 with hh|hh
    · have ha := layer_start hh h
      have hb := layer_start hh h'
      rw [abs_of_neg (not_le.mp hv)] at ha
      rw [abs_of_neg (not_le.mp (mt hy.mpr hv))] at hb
      simp only [lift,window_right ha.le,window_right hb.le]
    rw [lift_off b (by linarith : 0.05 ≤ |X|),lift_off b (by linarith : 0.05 ≤ |X|)]
  rw [lift_off b (by linarith : 0.05 ≤ |X|),lift_off b (by linarith : 0.05 ≤ |x|)]

end Climb.Ring
