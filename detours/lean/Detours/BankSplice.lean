import Detours.BankCount

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Bank


open Waves Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

open Collection Waves.Route

variable {N : Plan} {y : ℝ} {k : ℕ} {p : Plane} {L M : ℝ → ℝ}

theorem transition (N : Plan) (hk : 0 < k) (hy : edge k < y) :
    slide (4*k) y = 0 ∨ swing N y = 0 := by
  by_cases he : slide (4*k) y = 0
  · exact Or.inl he
  right
  have hn : (0:ℝ) < k := Nat.cast_pos.mpr hk
  rw [edge,within,add_zero,div_lt_iff₀ (by positivity)] at hy
  have hp : 0 < y := by nlinarith
  have hs : 0 < (1-((4*k:ℕ):ℝ)*y)*(2*((4*k:ℕ):ℝ))+1 :=
    lt_of_not_ge fun hh => he (smoothTransition.zero_of_nonpos hh)
  push_cast at hs
  have hu : (4*y)⁻¹ < k := by
    rw [← one_div,div_lt_iff₀ (by positivity)]
    linarith
  have hv : (k:ℝ)-1/8 < (4*y)⁻¹ := by
    rw [← one_div,lt_div_iff₀ (by positivity)]
    apply (mul_lt_mul_iff_right₀ hn).mp
    nlinarith
  have hf : cell (4*y) < k := (Nat.floor_lt (by positivity : 0 ≤ (4*y)⁻¹)).mpr hu
  have ht : (cell (4*y):ℝ)+1 ≤ k := by exact_mod_cast hf
  have ho : offset (4*y) ∉ Waves.active := by
    intro h;unfold offset at h;linarith [h.2]
  simp [swing,displace,angle,curve_off ho]

theorem line_agree (N : Plan) (hL : Slider L) (hM : Slider M) (p : Plane)
    (h : plain N L (p.2,p.1) = plain N M (p.2,p.1)) : mapHill N L p = mapHill N M p := by
  rcases matched N hL hM p.1 p.2 with he|he
  · exact he.1
  exact he.1.trans (h.trans he.2.symm)

theorem left_same (N : Plan) (hL : Slider L) (hM : Slider M) (p : Plane) (hp : p.1 ≤ 0) :
    mapHill N L p = mapHill N M p := by
  apply line_agree N hL hM
  rw [plain_left _ _ _ hp,plain_left _ _ _ hp]

theorem inner_half (N : Plan) (hk : 0 < k) (p : Plane) (hp : p.1 < edge k) :
    mapHill N (slide (4*k)) p = mapHill N (slide 0) p := by
  apply line_agree N (moving_slider _) (moving_slider _)
  rw [edge,within,add_zero,lt_div_iff₀ (by positivity)] at hp
  have he : slide (4*k) p.1 = slide 0 p.1 := by
    have ht : ((4*k:ℕ):ℝ)*p.1 ≤ 1 := by push_cast;linarith
    rw [slide,smoothTransition.one_of_one_le (show 1 ≤
      (1-((4*k:ℕ):ℝ)*p.1)*(2*((4*k:ℕ):ℝ))+1 from
        le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr ht) (by positivity)))]
    norm_num [slide]
  simp [plain,profile,top,he]

theorem outer_half (N : Plan) (hk : 0 < k) (p : Plane) (hp : edge k < p.1) :
    mapHill N (slide (4*k)) p = mapHill N still p := by
  apply line_agree N (moving_slider _) fixed_slider
  rcases transition N hk hp with h|h <;> simp [plain,profile,top,still,h]

end Bank
end Detours
