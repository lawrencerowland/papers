import Climb.Patch
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
namespace Climb.Ring


variable {x y t η u : ℝ} {i b : Bool} {k : ℕ}

variable {a : ℝ} {j : Bool}

theorem find_cut : ∃ a ∈ Icc (0:ℝ) 1, long a = 0.2 := by
  exact intermediate_value_Icc zero_le_one long_smooth.continuous.continuousOn
    (show (0.2:ℝ) ∈ Icc (long 0) (long 1) by rw [long_zero,long_one (by norm_num)];norm_num)

theorem middle_agree (ha : a ∈ Icc (0:ℝ) 1) (he : long a = 0.2)
    (hy : y ∈ Icc (-1-a) (1+a)) : land k η i (x,y) = land k η j (x,y) := by
  by_contra hh
  rcases le_total y 0 with h|h
  · rw [south _ _ _ _ h,south _ _ _ _ h] at hh
    obtain ⟨_,hv,_,hl⟩ := patch_of_ne hh
    have hd : |1+y| ≤ |a| := by rw [abs_of_nonneg ha.1,abs_le];constructor <;> linarith [hy.1,ha.1]
    linarith [long_shift hd,hl.1]
  rw [north _ _ _ _ h,north _ _ _ _ h] at hh
  obtain ⟨_,hv,_,hl⟩ := patch_of_ne hh
  have hd : |1-y| ≤ |a| := by rw [abs_of_nonneg ha.1,abs_le];constructor <;> linarith [hy.2,ha.1]
  linarith [long_shift hd,hl.1]

theorem exchange_back (k η i x) (ha : a ∈ Icc (0:ℝ) 1) (he : long a = 0.2)
    (hy : y ≤ -1-a) : land k η i (x,y) = land k η (!i) (x,-y) := by
  have hh : y ≤ 0 := by linarith [ha.1]
  rw [south _ _ _ _ hh,north _ _ _ _ (neg_nonneg.mpr hh),sub_neg_eq_add]
  have hv : 1+y ≤ 0 := by linarith [ha.1]
  have hd : |a| ≤ |1+y| := by rw [abs_of_nonneg ha.1,abs_of_nonpos hv];linarith
  have ht : 0.1 ≤ layer x (1+y) := by linarith [long_shift hd,long_le x (1+y)]
  simp only [chart,zone,raw,back _ _ _ hv,high_same η (mark (-1) x) (mark 1 x) ht]

theorem reflect (k η i x) (s : Set ℝ) (ha : a ∈ Icc (0:ℝ) 1) (he : long a = 0.2) :
    mass (column (land k η i) x) s (-2) (-1-a) =
      mass (column (land k η (!i)) x) s (1+a) 2 := by
  let S := Icc (1+a) 2 ∩ (column (land k η (!i)) x) ⁻¹' s
  have hh : Icc (-2:ℝ) (-1-a) ∩ (column (land k η i) x) ⁻¹' s =
      (fun t : ℝ => (-1)*t) ⁻¹' S := by
    ext y
    simp only [S,mem_preimage,mem_inter_iff,column,neg_one_mul]
    have equiv : y ∈ Icc (-2:ℝ) (-1-a) ↔ -y ∈ Icc (1+a) 2 := by
      constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
    rw [← equiv]
    apply and_congr_right
    intro hy
    rw [exchange_back k η i x ha he hy.2]
  unfold mass
  rw [hh,Real.volume_preimage_mul_left (by norm_num : (-1:ℝ) ≠ 0)]
  norm_num [S]

theorem columns (k η i) : Columns (land k η i) (land k η (!i)) := by
  intro x _ s hs
  obtain ⟨a,ha,he⟩ := find_cut
  let m (j : Bool) := mass (column (land k η j) x) s
  have H (j : Bool) : m j (-2) 2 = m j (-2) (-1-a) + m j (-1-a) (1+a) + m j (1+a) 2 := by
    have hc := col_cont (smooth k η j).continuous x
    unfold m
    rw [mass_split hc hs (b := 1+a) (by linarith [ha.1]) (by linarith [ha.2]),
      mass_split hc hs (b := -1-a) (by linarith [ha.2]) (by linarith [ha.1])]
  have hh : m i (-1-a) (1+a) = m (!i) (-1-a) (1+a) :=
    mass_congr (fun _ ht => middle_agree ha he ht) s
  have h₁ : m i (-2) (-1-a) = m (!i) (1+a) 2 := reflect k η i x s ha he
  have h₂ : m (!i) (-2) (-1-a) = m i (1+a) 2 := by
    simpa only [Bool.not_not] using reflect k η (!i) x s ha he
  change m i (-2) 2 = m (!i) (-2) 2
  rw [H i,H (!i),hh,h₁,h₂]
  exact (add_right_comm ..).trans ((congrArg (· + m (!i) (-1-a) (1+a)) (add_comm ..)).trans
    (add_right_comm ..))

theorem law (k η i) : Measure.map (land k η i) ground = Measure.map (land k η (!i)) ground :=
  (columns k η i).law (smooth k η i).continuous (smooth k η (!i)).continuous

end Climb.Ring
