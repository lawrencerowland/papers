import Detours.TiltScan
import Detours.ExpenseLimit

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Descent

variable {d B C η a : ℝ} {k : ℕ} {f : Plane → ℝ}

def scale (C a η : ℝ) := C / η^a

def Exchange (f : Plane → ℝ) (C a : ℝ) :=
  ∀ η, 0 < η → η ≤ 1 → ∀ d B, Can f P Q d B →
    ∃ r, r ≤ scale C a η ∧ Can f P Q r (B+η*(d+scale C a η))

theorem exchange (hf : ContDiff ℝ ∞ f) (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ C > 0, Exchange f C a := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2/a)
  have hka : 2 ≤ (k:ℝ)*a := ((div_lt_iff₀ ha).mp hk).le
  have hp : 0 < k := Nat.pos_of_ne_zero (by intro he; norm_num [he] at hka)
  obtain ⟨M,hm,hx,hy⟩ := lines_exist hf hp
  let C : ℝ := k * (8 + 12*32*(M*4^k)^a) + 1
  refine ⟨C,by unfold C;positivity,?_⟩
  intro η hη hη' d B hd
  obtain ⟨t,ht,h⟩ := affordable hf hm hp hx hy ha ha' hka hη
  obtain ⟨r,hr,hl⟩ := minimizer (tilt_cont hf.continuous t) ⟨d,hd.tilted ht⟩
  have hu : r ≤ scale C a η := by
    apply (h _ _ hr hl).trans
    have he : η^a ≤ 1 := Real.rpow_le_one hη.le hη' ha.le
    have he' : 0 < η^a := by positivity
    rw [scale,le_div_iff₀ he']
    unfold C
    field_simp
    nlinarith [show 0 ≤ (k:ℝ) from Nat.cast_nonneg _]
  refine ⟨r,hu,(hr.untilted ht).bigger ?_⟩
  linarith [mul_le_mul_of_nonneg_left hu hη.le]

theorem scale_double (hC : 0 < C) (ha : a ≤ 1/2) (hη : 0 < η) :
    scale C a (η/4) ≤ 2*scale C a η := by
  have h4 : (4:ℝ)^a ≤ 2 := by
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) ha).trans
    rw [← Real.sqrt_eq_rpow,Real.sqrt_le_iff]
    norm_num
  rw [scale,scale,Real.div_rpow hη.le (by norm_num),div_div_eq_mul_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

theorem shrink (h : Exchange f C a) (hC : 0 < C) (ha : a ≤ 1/2)
    (hd : Can f P Q d B) (n : ℕ) (hη : 0 < η) (hη' : η ≤ 1)
    (he : d ≤ scale C a (η/4^n)) :
    ∃ r, r ≤ scale C a η ∧ Can f P Q r (B + 6*η*scale C a η) := by
  induction n generalizing η with
  | zero =>
    rw [pow_zero,div_one] at he
    exact ⟨d,he,hd.bigger (le_add_of_nonneg_right (by unfold scale;positivity))⟩
  | succ n ih =>
    rw [pow_succ',← div_div] at he
    obtain ⟨r,hr,hb⟩ := ih (η := η/4) (by positivity) (by linarith) he
    obtain ⟨u,hu,hc⟩ := h η hη hη' r _ hb
    have hh := scale_double hC ha hη
    exact ⟨u,hu,hc.bigger (by linarith [mul_le_mul_of_nonneg_left hh hη.le,
      mul_le_mul_of_nonneg_left hr hη.le])⟩

end Descent
end Detours
