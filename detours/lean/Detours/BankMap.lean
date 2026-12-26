import Detours.BankParts

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Bank


open Waves Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

variable {L M : ℝ → ℝ} {N : Plan} {x y c K z a : ℝ}

def crown (N : Plan) (L : ℝ → ℝ) (y : ℝ) :=
  narrow (width y (swing N y)) (top L y (swing N y))

theorem lifted (hL : Slider L) (hy : y ≤ 1/128) (h : crown N L y x ≠ 0) :
    broad (swing N y) x = 1 ∧ |x| ≤ 3/16 := by
  have hs := swing_bound N y
  have hb := on_platform hL hs hy h
  refine ⟨hb,?_⟩
  have ht := broad_in (ne_zero_of_eq_one hb)
  unfold Descent.amplitude at hs
  linarith [abs_sub_abs_le_abs_sub x (swing N y)]

theorem old_rows (N : Plan) (L M : ℝ → ℝ) (x : ℝ) (hy : 1/128 ≤ y) :
    plain N L (x,y) = plain N M (x,y) := by
  simp [plain,profile,top,swing_zero N hy]

theorem if_changed (hL : Slider L) (hM : Slider M)
    (hx : plain N L (x,y) ≠ plain N M (x,y)) :
    y ∈ Ioo (0:ℝ) (1/128) ∧ broad (swing N y) x = 1 ∧ |x| ≤ 3/16 := by
  have hy : 0 < y := lt_of_not_ge fun h =>
    hx ((plain_left N L _ h).trans (plain_left N M _ h).symm)
  have hu : y < 1/128 := lt_of_not_ge fun h => hx (old_rows _ _ _ _ h)
  refine ⟨⟨hy,hu⟩,?_⟩
  by_cases hl : crown N L y x = 0
  · by_cases hm : crown N M y x = 0
    · unfold crown at hl hm
      exact (hx (by simp [plain,profile,hl,hm])).elim
    exact lifted hM hu.le hm
  exact lifted hL hu.le hl

theorem upper_row (L : ℝ → ℝ) (hy : y ∈ Icc (0:ℝ) (1/64))
    (hb : broad (swing N y) x = 1) (hx : |x| ≤ 3/16) :
    plain N L (x,y) = 400 + 100*S y + 300*S (4*y)*crown N L y x := by
  rw [right_eq _ _ _ hy.1,taper_full (by linarith : |x| ≤ 8/5),one_mul,profile,hb,mul_one,
    ← add_assoc,shelf hy,rest_lo hy.2]
  rfl

theorem above (L : ℝ → ℝ) (hy : y ∈ Ioo (0:ℝ) (1/128))
    (hb : broad (swing N y) x = 1) (hx : |x| ≤ 3/16) : 400 < plain N L (x,y) := by
  rw [upper_row L ⟨hy.1.le,by linarith [hy.2]⟩ hb hx]
  have hn : 0 ≤ crown N L y x := smoothTransition.nonneg _
  linarith [smoothTransition.pos_of_pos hy.1,
    mul_nonneg (smoothTransition.nonneg (4*y)) hn]

theorem same_below (N : Plan) (hL : Slider L) (hM : Slider M)
    (ha : a ≤ 400) (p : Plane) : a ≤ plain N L p ↔ a ≤ plain N M p := by
  rcases p with ⟨x,y⟩
  by_cases he : plain N L (x,y) = plain N M (x,y)
  · rw [he]
  obtain ⟨hy,hb,hx⟩ := if_changed hL hM he
  exact iff_of_true (ha.trans (above L hy hb hx).le) (ha.trans (above M hy hb hx).le)

theorem identical (N : Plan) (hL : Slider L) (hM : Slider M) (ha : a ≤ 400) :
    Water.Detour.dry (mapHill N L) a = Water.Detour.dry (mapHill N M) a := by
  ext p
  exact and_congr_right' (same_below N hL hM ha (across.map (wrap.map p)))

theorem clipped (N : Plan) (hL : Slider L) (hM : Slider M) (p : Plane) :
    min (mapHill N L p) 400 = min (mapHill N M p) 400 := by
  let z := across.map (wrap.map p)
  change min (plain N L z) 400 = min (plain N M z) 400
  by_cases h : plain N L z = plain N M z
  · rw [h]
  obtain ⟨hy,hb,hx⟩ := if_changed hL hM h
  exact (min_eq_right (above L hy hb hx).le).trans (min_eq_right (above M hy hb hx).le).symm

end Bank
end Detours
