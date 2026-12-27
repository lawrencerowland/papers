import Climb.Outside
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
namespace Climb.Ring


variable {x y t η u : ℝ} {i b : Bool} {k : ℕ}

theorem clipped (k b η u x y) :
    chart k b η u x y ≤ chart k b η u x (min 1 y) := by
  rcases le_total y 1 with h|h
  · rw [min_eq_right h]
  rw [min_eq_left h,at_pass,chart,at_edge _ _ _ _ _ (h.trans (le_abs_self _))]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (edge_nn x) (edge_le _)) (by norm_num)

theorem clip_near {r Y : ℝ} (hy : y ≤ 1) (h : |Y-y| < r) : |min 1 Y-y| < r := by
  rcases le_total Y 1 with H|H
  · rwa [min_eq_right H]
  rw [min_eq_left H]
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp h).2],by linarith [(abs_lt.mp h).2]⟩

theorem interior (he : Small η) (hz : (x,y) ∈ frame)
    (hm : IsLocalMaxOn (land k η i) frame (x,y)) : (x,y) ∈ Sard.inner := by
  by_contra hn
  have move {s t : ℝ} (hs : s ∈ strip) (ht : t ∈ Ioo (0:ℝ) 1) :
      (1-t)*s ∈ Ioo (-2:ℝ) 2 := by
    constructor <;> linarith [mul_le_mul_of_nonneg_left hs.1 (sub_nonneg.mpr ht.2.le),
      mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr ht.2.le),ht.1]
  have h : (x,y) ∈ strip ×ˢ strip := square_eq.symm ▸ hz
  obtain ⟨s,hs,hb⟩ := nearby hm (fun t => ((1-t)*x,(1-t)*y))
    (by fun_prop) (by simp) (fun _ hu => inner_sub ⟨move h.1 hu,move h.2 hu⟩)
  rw [rim _ _ _ hz hn] at hb
  exact (inside k i he ⟨move h.1 hs,move h.2 hs⟩).1.not_ge hb

theorem only (he : Small η) (hz : (x,y) ∈ frame)
    (hm : IsLocalMaxOn (land k η i) frame (x,y)) :
    (x,y) = ((-1:ℝ),(-1:ℝ)) ∨ (x,y) = ((1:ℝ),(1:ℝ)) := by
  have hi := interior he hz hm
  have hx : |x| < 2 := abs_lt.mpr hi.1
  have hy : |y| < 2 := abs_lt.mpr hi.2
  rw [abs_lt] at hy
  have H : ∀ᶠ p in 𝓝[frame] (x,y), land k η i p ≤ land k η i (x,y) := hm
  rw [nhdsWithin_eq_nhds.mpr (mem_of_superset (inner_open.mem_nhds hi) inner_sub)] at H
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp H
  have hu (X Y : ℝ) (hx' : |X-x| < r) (hy' : |Y-y| < r) :
      land k η i (X,Y) ≤ land k η i (x,y) := by
    apply hh
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact max_lt hx' hy'
  rcases le_total y 0 with h|h
  · left
    by_contra hn
    have h1 : 1+y ≤ 1 := by linarith
    have h2 : -1 < 1+y := by linarith [hy.1]
    have hn' : ¬ (x = -1 ∧ 1+y = 0) :=
      fun hd => hn (Prod.ext hd.1 (show y = -1 by linarith [hd.2]))
    obtain ⟨X,Y,hX,hY,hh'⟩ := on_chart he okN k (!i) hx (abs_le.mpr ⟨h2.le,h1⟩) h2 hn' r hr
    have hlt := clip_near h1 hY
    have ht := hu X (min 1 Y-1) hX (by rw [show min 1 Y-1-y = min 1 Y-(1+y) by ring];exact hlt)
    rw [at_south k η i X (min_le_left ..),south _ _ _ _ h] at ht
    exact hh'.not_ge ((clipped _ _ _ _ _ _).trans ht)
  right
  by_contra hn
  have h1 : 1-y ≤ 1 := by linarith
  have h2 : -1 < 1-y := by linarith [hy.2]
  have hn' : ¬ (x = 1 ∧ 1-y = 0) :=
    fun hd => hn (Prod.ext hd.1 (show y = 1 by linarith [hd.2]))
  obtain ⟨X,Y,hX,hY,hh'⟩ := on_chart he okP 0 i hx (abs_le.mpr ⟨h2.le,h1⟩) h2 hn' r hr
  have hlt := clip_near h1 hY
  have ht := hu X (1-min 1 Y) hX (by
    rw [show 1-min 1 Y-y = 1-y-min 1 Y by ring,abs_sub_comm];exact hlt)
  rw [at_north k η i X (min_le_left ..),north _ _ _ _ h] at ht
  exact hh'.not_ge ((clipped _ _ _ _ _ _).trans ht)

theorem admissible (he : Small η) (k i) : Admissible (land k η i) := by
  refine ⟨smooth k η i,fun _ => rim k η i,fun _ hp => (inside k i he hp).1,
    peak_left k η i,peak_right k η i,?_⟩
  rintro ⟨x,y⟩ hp
  refine ⟨only he hp,fun h => ?_⟩
  have hh : land k η i (x,y) = 800 :=
    h.elim (fun h => h.symm ▸ peak_left k η i) (fun h => h.symm ▸ peak_right k η i)
  apply IsMaxOn.localize
  intro q hq
  rw [hh]
  by_cases hi : q ∈ Sard.inner
  · exact (inside k i he hi).2
  change land k η i q ≤ 800
  rw [rim k η i hq hi]
  norm_num

end Climb.Ring
