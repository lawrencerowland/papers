import Climb.RViews
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
open Water Water.Detour Detours
open Detours.Descent (fits Can fits_iff Account)
namespace Climb.Ring


variable {x y t η u : ℝ} {i b : Bool} {k : ℕ}
variable {s t₀ a d c : ℝ} {T : Trip frame P Q d}

def southRing (p : Plane) := layer p.1 (1+p.2)
def northRing (p : Plane) := layer p.1 (1-p.2)

theorem south_cont : Continuous southRing := by
  unfold southRing layer
  exact continuous_const.sub ((continuous_const.sub (side_smooth.continuous.comp continuous_fst)).mul
    (continuous_const.sub (long_smooth.continuous.comp (continuous_const.add continuous_snd))))
theorem north_cont : Continuous northRing := by
  unfold northRing layer
  exact continuous_const.sub ((continuous_const.sub (side_smooth.continuous.comp continuous_fst)).mul
    (continuous_const.sub (long_smooth.continuous.comp (continuous_const.sub continuous_snd))))

theorem start_layer : southRing P = 0 := by
  change layer (-1) (1+(-1)) = 0
  rw [add_neg_cancel,layer_axis,side_zero (by norm_num)]
theorem end_layer : southRing Q = 1 :=
  layer_end 1 (by norm_num : 1 ≤ |(1:ℝ)+1|)

theorem south_inside {p : Plane} (h : southRing p < 1) : p.2 < 0 := by
  by_contra! hy
  have hh : southRing p = 1 := layer_end p.1
    (le_trans (by linarith : 1 ≤ 1+p.2) (le_abs_self _))
  linarith
theorem north_inside {p : Plane} (h : northRing p < 1) : 0 < p.2 := by
  by_contra! hy
  have hh : northRing p = 1 := layer_end p.1
    (le_trans (by linarith : 1 ≤ 1-p.2) (le_abs_self _))
  linarith

theorem valley (k η i x) : land k η i (x,0) ≤ 400 := by
  rw [valley_height]
  linarith [edge_le x]

theorem later_screen (T : Trip frame P Q d) (hs : s ≤ d) (hl : southRing (T.go s) ≤ 0.5) :
    ∃ t ∈ Icc s d, southRing (T.go t) = 0.5 := by
  have hv : (0.5:ℝ) ∈ Icc (southRing (T.go s)) (southRing (T.go d)) :=
    ⟨hl,by rw [T.stop,end_layer];norm_num⟩
  exact intermediate_value_Icc hs (south_cont.comp T.lipschitz.continuous).continuousOn hv

theorem south_drop (hb : billed (land k η i) T c) (hs : s ∈ Icc (0:ℝ) d)
    (hl : southRing (T.go s) ≤ 0.5) :
    800 - land k η i (T.go s) + (800-6*η - 400) ≤ c := by
  obtain ⟨t,ht,hL⟩ := later_screen T hs.2 hl
  have hy := south_inside (by linarith : southRing (T.go t) < 1)
  obtain ⟨z,hz,hz'⟩ := visits T ht.2 hy.le (by norm_num)
  have hh := two_drops T hb hs.1 ht.1 hz.1 hz.2
  have hv : land k η i (T.go z) ≤ 400 := by
    change land k η i ((T.go z).1,(T.go z).2) ≤ 400
    rw [hz']
    exact valley ..
  have he : land k η i (T.go t) = 800-6*η :=
    (south _ _ _ _ hy.le).trans (at_screen _ _ _ _ hL)
  rw [peak_left,he] at hh
  linarith

theorem earlier_valley (T : Trip frame P Q d) (hs : 0 ≤ s) (hy : 0 ≤ (T.go s).2) :
    ∃ t ∈ Icc (0:ℝ) s, (T.go t).2 = 0 := by
  have hv : (0:ℝ) ∈ Icc (T.go 0).2 (T.go s).2 :=
    ⟨by rw [T.start];norm_num [P],hy⟩
  exact intermediate_value_Icc hs T.lipschitz.continuous.snd.continuousOn hv

theorem north_drop (hb : billed (land k η i) T c) (hs : s ∈ Icc (0:ℝ) d)
    (hl : northRing (T.go s) ≤ 0.5) :
    800 - 400 + (800-6*η - land k η i (T.go s)) ≤ c := by
  have hy := north_inside (by linarith : northRing (T.go s) < 1)
  obtain ⟨z,hz,hz'⟩ := earlier_valley T hs.1 hy.le
  have hw : (0.5:ℝ) ∈ Icc (northRing (T.go s)) (northRing (T.go z)) := by
    refine ⟨hl,?_⟩
    rw [northRing,hz',layer_end _ (by norm_num)]
    norm_num
  obtain ⟨t,ht,hL⟩ := intermediate_value_Icc' hz.2
    (north_cont.comp T.lipschitz.continuous).continuousOn hw
  change northRing (T.go t) = 0.5 at hL
  have hh := two_drops T hb hz.1 ht.1 ht.2 hs.2
  have hv : land k η i (T.go z) ≤ 400 := by
    change land k η i ((T.go z).1,(T.go z).2) ≤ 400
    rw [hz']
    exact valley ..
  have he : land k η i (T.go t) = 800-6*η :=
    (north _ _ _ _ (north_inside (by linarith : northRing (T.go t) < 1)).le).trans
      (at_screen _ _ _ _ hL)
  rw [peak_left,he] at hh
  linarith

theorem price_floor (he : Small η) (hb : billed (land k η i) T c) (hs : s ∈ Icc (0:ℝ) d)
    {j : Bool} (h : land k η i (T.go s) ≠ land k η j (T.go s)) :
    4 + 2/15 ≤ d ∧ 412 - 106*η ≤ c := by
  obtain ⟨hp,hh⟩ := patches he (show land k η i ((T.go s).1,(T.go s).2) ≠
    land k η j ((T.go s).1,(T.go s).2) from h)
  have hlow : land k η i (T.go s) ≤ 788+100*η := (hh i).2
  have hd := north_bound T hs
  rcases hp with ⟨_,hx,hy,_,ht⟩|⟨_,hx,hy,_,ht⟩
  · have hl : southRing (T.go s) ≤ 0.5 := by
      rw [southRing,layer_mid (by linarith : |(T.go s).1| ≤ 1.2)]
      linarith [ht.2]
    exact ⟨by linarith [neg_le_abs (T.go s).2],by linarith [south_drop hb hs hl]⟩
  have hl : northRing (T.go s) ≤ 0.5 := by
    rw [northRing,layer_mid (by linarith : |(T.go s).1| ≤ 1.2)]
    linarith [ht.2]
  exact ⟨by linarith [le_abs_self (T.go s).2],by linarith [north_drop hb hs hl]⟩

end Climb.Ring
