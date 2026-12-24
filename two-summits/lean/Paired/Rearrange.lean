import Paired.Table
/-! The new rear table has the exact column laws of A. -/
noncomputable section
open Set Real MeasureTheory TwoSummits
open scoped ENNReal
namespace Paired.Third
variable (x : ℝ) (E : Set ℝ)

theorem fixed_lower : EqOn (column raw.hill x) (height false x) (Icc (-2) (-1/4)) := by
  intro y hy
  rw [column,raw_height,height]
  rcases le_total y (-1) with h|h
  · have hh : y ∈ Icc (-2:ℝ) (-1) := ⟨hy.1,h⟩
    rw [← near_R hh,← part_near false hh,← near_p hh,← line_near hh]
  have hh : y ∈ Icc (-1:ℝ) (-1/4) := ⟨h,hy.2⟩
  rw [← slope_R hh,← part_down false hh,← slope_p hh,← line_down hh]

theorem fixed_upper : EqOn (column raw.hill x) (height false x) (Icc (11/8) 2) := by
  intro y hy
  rw [column,raw_height,height,last_p (by linarith [hy.1]),spine_rear (by linarith [hy.1])]
  rcases le_total y (15/8) with h|h
  · rw [← lower_R ⟨hy.1,h⟩,← part_A₄ ⟨hy.1,h⟩]
  rw [← tail_R ⟨h,hy.2⟩,← part_tail false ⟨h,hy.2⟩]

theorem translate {a b c d u v y : ℝ} (ha : a+1/2 = c) (hb : b+1/2 = d) :
    segment a b u v y = segment c d u v (y+1/2) := by
  rw [← ha,← hb,segment,segment,ramp,ramp]
  ring_nf

theorem moved : mass (column raw.hill x) E (-1/4) (3/4) =
    mass (height false x) E (1/4) (5/4) := by
  have he := read_mass (f := column raw.hill x) (g := height false x)
    (a := -1/4) (b := 3/4) (p := -1/2) (d := 1) (u := 1/4) (v := 5/4) E one_ne_zero
    (by
      intro y hy
      dsimp only
      rw [div_one,show y- -1/2 = y+1/2 by ring,column,raw_height,height]
      rcases le_total y (1/2) with h|h
      · have hh : y+1/2 ∈ Icc (1/4:ℝ) 1 := ⟨by linarith [hy.1],by linarith⟩
        rw [← rise_R ⟨hy.1,h⟩,← rise_p ⟨hy.1,h⟩,← part_up false hh,← line_up hh]
        exact congrArg₂ (colHeight x) (translate (by norm_num) (by norm_num))
          (translate (by norm_num) (by norm_num))
      have hh : y+1/2 ∈ Icc (1:ℝ) (5/4) := ⟨by linarith,by linarith [hy.2]⟩
      rw [← fall_R ⟨h,hy.2⟩,← fall_p ⟨h,hy.2⟩,← part_back false hh,← line_back hh]
      exact congrArg₂ (colHeight x) (translate (by norm_num) (by norm_num))
        (translate (by norm_num) (by norm_num)))
    (by
      intro y
      rw [mem_Icc,mem_Icc]
      constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith)
  simpa using he

theorem five_units : mass (column raw.hill x) E (3/4) (11/8) =
    ENNReal.ofReal (5/8) * unitMass x E 710 720 := by
  unfold unitMass
  rw [show (5:ℝ)/8 = 11/8-3/4 by norm_num,
    ← rescale_rev _ _ (by norm_num : (3:ℝ)/4 < 11/8)]
  apply mass_congr
  intro y hy
  rw [column,raw_height,last_p hy.1,← upper_R hy,segment,ramp]
  dsimp only
  rw [show (y-11/8)/(3/4-11/8) = 1-(y-3/4)/(11/8-3/4) by ring,step_flip]
  congr 1
  ring

theorem amount : mass (column raw.hill x) E (3/4) (11/8) =
    mass (height false x) E (-1/4) 0 + mass (height false x) E 0 (1/4) +
    mass (height false x) E (5/4) (11/8) := by
  rw [five_units,contribution_rev x E part_A₁ (by norm_num)
      (fun _ ⟨ha,hb⟩ => spine_mid ⟨by linarith,by linarith⟩),
    contribution x E part_A₂ (by norm_num)
      (fun _ ⟨ha,hb⟩ => spine_mid ⟨by linarith,by linarith⟩),
    contribution_rev x E part_A₃ (by norm_num) (fun _ hy => spine_rear hy.1),
    ← add_mul,← add_mul,← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem raw_columns : Columns raw.hill (original false) := by
  intro x _ s hs
  change mass _ _ _ _ = mass (height false x) s (-2) 2
  have hc := col_cont raw.smooth.continuous x
  have hd := height_continuous false x
  rw [mass_split hc hs (by norm_num : (-2:ℝ) ≤ -1/4) (by norm_num),
    mass_split hc hs (by norm_num : (-1:ℝ)/4 ≤ 3/4) (by norm_num),
    mass_split hc hs (by norm_num : (3:ℝ)/4 ≤ 11/8) (by norm_num),
    mass_congr (fixed_lower x),mass_congr (fixed_upper x),moved,amount,
    mass_split (c := 2) hd hs (by norm_num : (-2:ℝ) ≤ -1/4) (by norm_num),
    mass_split (c := 2) hd hs (by norm_num : (-1:ℝ)/4 ≤ 0) (by norm_num),
    mass_split (c := 2) hd hs (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num),
    mass_split (c := 2) hd hs (by norm_num : (1:ℝ)/4 ≤ 5/4) (by norm_num),
    mass_split (c := 2) hd hs (by norm_num : (5:ℝ)/4 ≤ 11/8) (by norm_num)]
  ring

end Paired.Third
