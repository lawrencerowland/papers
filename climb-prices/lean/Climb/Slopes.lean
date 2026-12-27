import Climb.Trench
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
namespace Climb


variable {x y t u : ℝ}
theorem okN : |(-1:ℝ)| ≤ 1 := by norm_num
theorem okP : |(1:ℝ)| ≤ 1 := by norm_num

theorem part0 (i : Bool) (hx : x ∈ strip) :
    StrictMonoOn (raw i x) (Icc (-2) (-1)) := by
  intro r hr s hs h
  rw [row0 i x hr,row0 i x hs]
  exact segment_up (by norm_num) (by linarith [(high hx okN).1]) hr hs h

theorem part1 (i : Bool) (hx : x ∈ strip) :
    StrictAntiOn (raw i x) (Icc (-1) (-0.9)) := by
  intro r hr s hs h
  rw [row1 i x hr,row1 i x hs]
  exact segment_down (by norm_num) (by linarith [(high hx okN).1]) hr hs h

theorem part3 (i : Bool) (hx : x ∈ strip) :
    StrictAntiOn (raw i x) (Icc (-0.5) 0) := by
  intro r hr s hs h
  rw [row3 i x hr,row3 i x hs]
  exact segment_down (by norm_num) (by linarith [(base_bounds hx).1]) hr hs h

theorem part4 (i : Bool) (hx : x ∈ strip) :
    StrictMonoOn (raw i x) (Icc 0 1) := by
  intro r hr s hs h
  rw [row4 i x hr,row4 i x hs]
  exact segment_up (by norm_num) (by linarith [(high hx okP).1]) hr hs h

theorem part5 (i : Bool) (hx : x ∈ strip) :
    StrictAntiOn (raw i x) (Icc 1 1.35) := by
  intro r hr s hs h
  rw [row5 i x hr,row5 i x hs]
  exact segment_down (by norm_num) (by linarith [(high hx okP).1]) hr hs h

theorem part7 (i : Bool) (hx : x ∈ strip) :
    StrictAntiOn (raw i x) (Icc 1.75 2) := by
  intro r hr s hs h
  rw [row7 i x hr,row7 i x hs]
  exact segment_down (by norm_num) (by linarith [(base_bounds hx).1]) hr hs h


theorem part2a (i : Bool) (hx : x ∈ strip) :
    StrictAntiOn (raw i x) (Icc (-0.9) (-0.75)) := by
  intro r hr s hs h
  rw [row2 i x ⟨hr.1,by linarith [hr.2]⟩,row2 i x ⟨hs.1,by linarith [hs.2]⟩]
  exact trench_drop i hx ⟨by linarith [hr.1],by linarith [hr.2]⟩
    ⟨by linarith [hs.1],by linarith [hs.2]⟩ (by linarith)

theorem part6a (i : Bool) (hx : x ∈ strip) :
    StrictAntiOn (raw i x) (Icc 1.35 1.5) := by
  intro r hr s hs h
  rw [row6 i x ⟨hr.1,by linarith [hr.2]⟩,row6 i x ⟨hs.1,by linarith [hs.2]⟩]
  exact trench_drop (!i) hx ⟨by linarith [hr.1],by linarith [hr.2]⟩
    ⟨by linarith [hs.1],by linarith [hs.2]⟩ (by linarith)

theorem south_down (i : Bool) (hx : x ∈ strip) :
    StrictAntiOn (raw i x) (Icc (-1) (-0.75)) :=
  anti_join (v := -0.9) (by norm_num) (by norm_num) (part1 i hx) (part2a i hx)

theorem north_down (i : Bool) (hx : x ∈ strip) :
    StrictAntiOn (raw i x) (Icc 1 1.5) :=
  anti_join (v := 1.35) (by norm_num) (by norm_num) (part5 i hx) (part6a i hx)

theorem part2up (i : Bool) (h : 0 < loss x) :
    StrictMonoOn (raw i x) (Icc (-0.75) (-0.5)) := by
  intro r hr s hs k
  rw [row2 i x ⟨by linarith [hr.1],hr.2⟩,row2 i x ⟨by linarith [hs.1],hs.2⟩]
  exact trench_rise i h ⟨by linarith [hr.1],by linarith [hr.2]⟩
    ⟨by linarith [hs.1],by linarith [hs.2]⟩ (by linarith)

theorem part2down (i : Bool) (h : loss x < 0) :
    StrictAntiOn (raw i x) (Icc (-0.75) (-0.5)) := by
  intro r hr s hs k
  rw [row2 i x ⟨by linarith [hr.1],hr.2⟩,row2 i x ⟨by linarith [hs.1],hs.2⟩]
  exact trench_fall i h ⟨by linarith [hr.1],by linarith [hr.2]⟩
    ⟨by linarith [hs.1],by linarith [hs.2]⟩ (by linarith)

theorem part6up (i : Bool) (h : 0 < loss x) :
    StrictMonoOn (raw i x) (Icc 1.5 1.75) := by
  intro r hr s hs k
  rw [row6 i x ⟨by linarith [hr.1],hr.2⟩,row6 i x ⟨by linarith [hs.1],hs.2⟩]
  exact trench_rise (!i) h ⟨by linarith [hr.1],by linarith [hr.2]⟩
    ⟨by linarith [hs.1],by linarith [hs.2]⟩ (by linarith)

theorem part6down (i : Bool) (h : loss x < 0) :
    StrictAntiOn (raw i x) (Icc 1.5 1.75) := by
  intro r hr s hs k
  rw [row6 i x ⟨by linarith [hr.1],hr.2⟩,row6 i x ⟨by linarith [hs.1],hs.2⟩]
  exact trench_fall (!i) h ⟨by linarith [hr.1],by linarith [hr.2]⟩
    ⟨by linarith [hs.1],by linarith [hs.2]⟩ (by linarith)

theorem raw_inside (i : Bool) (hx : x ∈ strip) (hy : y ∈ Ioo (-2:ℝ) 2) :
    0 < raw i x y ∧ raw i x y ≤ 800 := by
  have ⟨hs,hs'⟩ := high hx okN
  have ⟨ht,ht'⟩ := high hx okP
  have ⟨hw,hw',_,_⟩ := base_bounds hx
  rcases le_total y (-1) with h|lo
  · have H := part0 i hx
    have h₁ := H (left_mem_Icc.mpr (by norm_num)) ⟨hy.1.le,h⟩ hy.1
    have h₂ := H.monotoneOn ⟨hy.1.le,h⟩ (right_mem_Icc.mpr (by norm_num)) h
    rw [at0L] at h₁
    rw [at0R] at h₂
    exact ⟨h₁,h₂.trans hs'⟩
  rcases le_total y (-0.9) with h|lo'
  · have H := (part1 i hx).antitoneOn
    have h₁ := H (left_mem_Icc.mpr (by norm_num)) ⟨lo,h⟩ lo
    have h₂ := H ⟨lo,h⟩ (right_mem_Icc.mpr (by norm_num)) h
    rw [at0R] at h₁
    rw [at1R] at h₂
    exact ⟨by linarith,h₁.trans hs'⟩
  rcases le_total y (-0.5) with h|l2
  · rw [row2 i x ⟨lo',h⟩]
    have ⟨hl,hu⟩ := trench_bounds i hx (show y+0.9 ∈ Icc (0:ℝ) 0.4 from
      ⟨by linarith,by linarith⟩)
    constructor <;> linarith
  rcases le_total y 0 with h|l3
  · have H := (part3 i hx).antitoneOn
    have h₁ := H (left_mem_Icc.mpr (by norm_num)) ⟨l2,h⟩ l2
    have h₂ := H ⟨l2,h⟩ (right_mem_Icc.mpr (by norm_num)) h
    rw [at3L] at h₁
    rw [at3R] at h₂
    constructor <;> linarith
  rcases le_total y 1 with h|l4
  · have H := (part4 i hx).monotoneOn
    have h₁ := H (left_mem_Icc.mpr (by norm_num)) ⟨l3,h⟩ l3
    have h₂ := H ⟨l3,h⟩ (right_mem_Icc.mpr (by norm_num)) h
    rw [at3R] at h₁
    rw [at4R] at h₂
    constructor <;> linarith
  rcases le_total y 1.35 with h|l5
  · have H := (part5 i hx).antitoneOn
    have h₁ := H (left_mem_Icc.mpr (by norm_num)) ⟨l4,h⟩ l4
    have h₂ := H ⟨l4,h⟩ (right_mem_Icc.mpr (by norm_num)) h
    rw [at4R] at h₁
    rw [at5R] at h₂
    constructor <;> linarith
  rcases le_total y 1.75 with h|l6
  · rw [row6 i x ⟨l5,h⟩]
    have ⟨hl,hu⟩ := trench_bounds (!i) hx (show y-1.35 ∈ Icc (0:ℝ) 0.4 from
      ⟨by linarith,by linarith⟩)
    constructor <;> linarith
  have H := part7 i hx
  have h₁ := H.antitoneOn (left_mem_Icc.mpr (by norm_num)) ⟨l6,hy.2.le⟩ l6
  have h₂ := H ⟨l6,hy.2.le⟩ (right_mem_Icc.mpr (by norm_num)) hy.2
  rw [at7L] at h₁
  rw [at7R] at h₂
  constructor <;> linarith

end Climb
