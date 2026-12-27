import Climb.Admissible
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
namespace Climb


variable {x y r : ℝ} {i j : Bool}

theorem pulse_off (hr : r ≤ 0.14 ∨ 0.16 ≤ r) : pulse r = 0 := by
  unfold pulse
  rcases hr with h|h
  · rw [before (by norm_num) h,before (by norm_num) (show r ≤ 0.15 by linarith),sub_self]
  rw [after (by norm_num) (show 0.15 ≤ r by linarith),after (by norm_num) h,sub_self]

theorem same_raw (i j : Bool) (x : ℝ)
    (h : y ≤ -0.76 ∨ -0.74 ≤ y ∧ y ≤ 1.49 ∨ 1.51 ≤ y) :
    raw i x y = raw j x y := by
  have h₁ : pulse (y+0.9) = 0 := by
    apply pulse_off
    rcases h with h|⟨h,_⟩|h
    · left; linarith
    · right; linarith
    · right; linarith
  have h₂ : pulse (y-1.35) = 0 := by
    apply pulse_off
    rcases h with h|⟨_,h⟩|h
    · left; linarith
    · left; linarith
    · right; linarith
  simp only [raw,trench,h₁,h₂,mul_zero]

theorem exchange (i : Bool) (x : ℝ) (s : Set ℝ) :
    mass (column (hill i) x) s (-0.9) (-0.5) =
      mass (column (hill (!i)) x) s 1.35 1.75 := by
  unfold mass
  let S := Icc (1.35:ℝ) 1.75 ∩ (column (hill (!i)) x) ⁻¹' s
  have he : Icc (-0.9:ℝ) (-0.5) ∩ (column (hill i) x) ⁻¹' s =
      (fun t : ℝ => t+2.25) ⁻¹' S := by
    ext y
    simp only [S,mem_preimage,mem_inter_iff,column,hill]
    have equiv : y ∈ Icc (-0.9:ℝ) (-0.5) ↔ y+2.25 ∈ Icc (1.35:ℝ) 1.75 := by
      constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
    rw [← equiv]
    apply and_congr_right
    intro hy
    rw [row2 i x hy,row6 (!i) x (equiv.mp hy),Bool.not_not,show y+2.25-1.35 = y+0.9 by ring]
  rw [he,measure_preimage_add_right]

theorem columns (i : Bool) : Columns (hill i) (hill (!i)) := by
  intro x _ s hs
  let m (j : Bool) := mass (column (hill j) x) s
  have split (j : Bool) : m j (-2) 2 = m j (-2) (-0.9) + m j (-0.9) (-0.5) +
      m j (-0.5) 1.35 + m j 1.35 1.75 + m j 1.75 2 := by
    have hc := col_cont (smooth j).continuous x
    unfold m
    rw [mass_split hc hs (b := 1.75) (by norm_num) (by norm_num),
      mass_split hc hs (b := 1.35) (by norm_num) (by norm_num),
      mass_split hc hs (b := -0.5) (by norm_num) (by norm_num),
      mass_split hc hs (b := -0.9) (by norm_num) (by norm_num)]
  have hl : m i (-2) (-0.9) = m (!i) (-2) (-0.9) := by
    apply mass_congr
    intro y hy
    simp only [column,hill,same_raw i (!i) x (show y ≤ -0.76 ∨ _ from .inl (by linarith [hy.2]))]
  have hm : m i (-0.5) 1.35 = m (!i) (-0.5) 1.35 := by
    apply mass_congr
    intro y hy
    simp only [column,hill,same_raw (y := y) i (!i) x
      (Or.inr (Or.inl ⟨by linarith [hy.1],by linarith [hy.2]⟩))]
  have hr : m i 1.75 2 = m (!i) 1.75 2 := by
    apply mass_congr
    intro y hy
    simp only [column,hill,same_raw (y := y) i (!i) x (Or.inr (Or.inr (by linarith [hy.1])))]
  have ha : m i (-0.9) (-0.5) = m (!i) 1.35 1.75 := exchange i x s
  have hb : m (!i) (-0.9) (-0.5) = m i 1.35 1.75 := by
    simpa only [Bool.not_not] using exchange (!i) x s
  change m i (-2) 2 = m (!i) (-2) 2
  rw [split i,split (!i),hl,hm,hr,ha,hb]
  have swap (a b c d e : ℝ≥0∞) : a + b + c + d + e = a + d + c + b + e := by
    rw [add_right_comm (a+b) c d,add_right_comm a b d,add_right_comm (a+d) b c]
  exact swap ..

theorem law (i : Bool) : Measure.map (hill i) ground = Measure.map (hill (!i)) ground :=
  (columns i).law (smooth i).continuous (smooth (!i)).continuous

end Climb
