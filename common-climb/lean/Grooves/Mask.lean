import Grooves.Frequency

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Linear
variable {p q : Plane} {a L : ℝ}

theorem dist_nonneg (p q : Plane) : 0 ≤ euclidean.step p q :=
  (abs_nonneg _).trans (euclidean.horiz _ _)

theorem wave_bound (n : ℕ) (p : Plane) : |wave n p| ≤ 1 := by
  rw [wave,abs_le]
  constructor <;> linarith [Real.cos_le_one (phase n p),Real.neg_one_le_cos (phase n p)]

theorem cos_lip (x y : ℝ) : |Real.cos x-Real.cos y| ≤ |x-y| := by
  rw [Real.cos_sub_cos,abs_mul,abs_mul]
  have h := Real.abs_sin_le_abs (x:=(x-y)/2)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  norm_num
  have hu := mul_le_mul (abs_sin_le_one ((x+y)/2)) h
    (abs_nonneg _) (by norm_num)
  linarith

theorem wave_lip (n : ℕ) (hp : A p ≠ 0) (hq : A q ≠ 0) :
    |wave n p-wave n q| ≤ 100*π*n*euclidean.step p q := by
  have h := cos_lip (phase n q) (phase n p)
  have h1 : |phase n q-phase n p| ≤ 200*π*n*euclidean.step p q := by
    rw [show phase n q-phase n p = 200*π*n*(z q-z p) by unfold phase;ring,
      abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 200*π*n by positivity),abs_sub_comm (z q)]
    exact mul_le_mul_of_nonneg_left (near hp hq) (by positivity)
  rw [wave,wave,← sub_div,sub_sub_sub_cancel_left,abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

theorem masked (n : ℕ) (p q : Plane) :
    |A p*wave n p-A q*wave n q| ≤ |A p-A q| + 200*π*n*euclidean.step p q := by
  have hz := mul_nonneg (show (0:ℝ) ≤ 200*π*n by positivity) (dist_nonneg p q)
  by_cases hp : A p = 0
  · rw [hp,zero_mul,zero_sub,zero_sub,abs_neg,abs_neg,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (wave_bound n q)).trans
      (le_add_of_nonneg_right hz)
  by_cases hq : A q = 0
  · rw [hq,zero_mul,sub_zero,sub_zero,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (wave_bound n p)).trans
      (le_add_of_nonneg_right hz)
  rw [show A p*wave n p-A q*wave n q =
    (A p-A q)*wave n p + A q*(wave n p-wave n q) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have hv := mul_le_mul (mask_bounds q) (wave_lip n hp hq) (abs_nonneg _) (by norm_num)
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (wave_bound n p))
    (by linarith)

/-- The fixed background and its mask have finite slope independently of n and a. -/
theorem uniform_caps : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (n : ℕ) (a : ℝ) (ha : a ∈ Icc (0:ℝ) 6),
      SlopeCap (hill (train n ha)) (K + 200*π*n*a) := by
  obtain ⟨L,hL,hb⟩ := has_cap (admissible bare)
  obtain ⟨M,hM,hc⟩ := has_cap (admissible cover)
  refine ⟨L+6*(L+M),by positivity,?_⟩
  intro n a ha
  have ha' := ha.1
  refine ⟨by positivity,?_⟩
  intro p hp q hq
  have he := hb p hp q hq
  have hu : |A p-A q| ≤ (L+M)*euclidean.step p q := by
    rw [mask_from_cover,mask_from_cover,sub_sub_sub_comm]
    apply (abs_sub _ _).trans
    linarith [hc p hp q hq]
  rw [split_hill ha,split_hill ha,sub_sub_sub_comm,mul_assoc,mul_assoc a (A q),← mul_sub]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg ha']
  have h1 := mul_le_mul_of_nonneg_left (masked n p q) ha'
  have h2 := mul_le_mul ha.2 hu (abs_nonneg _) (by norm_num)
  linarith

theorem turn_cap {f : Plane → ℝ} (hf : SlopeCap f L) : SlopeCap (turn f) L := by
  refine ⟨hf.1,?_⟩
  intro p hp q hq
  have h := hf.2 (-p) (box_neg hp) (-q) (box_neg hq)
  have eq : euclidean.step (-p) (-q) = euclidean.step p q := by
    rw [euclidean.step_comm p q]
    simp only [Ruler.step,Prod.fst_neg,Prod.snd_neg,neg_sub_neg]
  rw [eq] at h
  exact h

end Linear
end Grooves
