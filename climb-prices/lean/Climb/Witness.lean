import Climb.Road
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
open Water Water.Detour Detours Detours.Descent
namespace Climb


variable {x y d B : ℝ}

theorem rise_or_fall (i : Bool) (x : ℝ) :
    MonotoneOn (raw i x) (Icc (-0.75) (-0.5)) ∨ AntitoneOn (raw i x) (Icc (-0.75) (-0.5)) := by
  rcases lt_trichotomy 0 (loss x) with h|h|h
  · exact .inl (part2up i h).monotoneOn
  · left
    intro r hr s hs _
    have H (t) (ht : t ∈ Icc (-0.75:ℝ) (-0.5)) : raw i x t = bank x := by
      rw [row2 i x ⟨by linarith [ht.1],ht.2⟩,trench_flat i h.symm (by linarith [ht.1])]
    rw [H r hr,H s hs]
  exact .inr (part2down i h).antitoneOn

theorem route (i : Bool) (hx : x ∈ Icc (1:ℝ) 1.5) :
    fits (hill i) (4 + 2*(x-1)) (400 + max (loss x + cut i x) 0) := by
  have hx' : |x| ≤ 1.6 := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hs : x ∈ strip := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have h₁ := up_column (i := i) hx' (by norm_num) (by norm_num) (by norm_num)
    (Or.inr (south_down i hs).antitoneOn)
    (B := top (-1) x - (bed x - cut i x))
    (by linarith [(base_bounds hs).2.2.2,(cut_range i x).1,(high hs okN).1])
    (by rw [at0R,atFirst])
  have h₂ := up_column (i := i) hx' (by norm_num) (by norm_num) (by norm_num)
    (rise_or_fall i x) (B := max (loss x + cut i x) 0 - (loss x + cut i x))
    (sub_nonneg.mpr (le_max_left _ _))
    (by rw [atFirst,at3L,bed]; linarith [le_max_right (loss x + cut i x) 0])
  have h₃ := up_column (i := i) hx' (by norm_num) (by norm_num) (by norm_num)
    (Or.inr (part3 i hs).antitoneOn) (B := bank x - 400)
    (by linarith [(base_bounds hs).1]) (by rw [at3L,at3R])
  have h₄ := up_column (i := i) hx' (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (part4 i hs).monotoneOn) (B := 0) le_rfl
    (by rw [at3R,at4R];linarith [(high hs okP).1])
  have h := (((((head_east i hx).join h₁).join h₂).join h₃).join h₄).join (turn_west i hx)
  apply fits_iff.mpr
  convert h using 1
  · ring
  unfold bed
  ring

theorem fast (i : Bool) : fits (hill i) 4 415 := by
  have h := route i (show (1:ℝ) ∈ Icc 1 1.5 by norm_num)
  rw [loss_mid (by norm_num),before (by norm_num) (show (1:ℝ) ≤ 1.2 by norm_num),
    cut_off i (.inl (by norm_num))] at h
  norm_num at h
  exact h

theorem cheap (i : Bool) : fits (hill i) 5 400 := by
  have h := route i (show (1.5:ℝ) ∈ Icc 1 1.5 by norm_num)
  rw [loss_edge (.inr le_rfl),cut_off i (.inr (by norm_num))] at h
  norm_num at h
  exact h

theorem specialA : fits (hill false) 4.5 411 := by
  have h := route false (show (1.25:ℝ) ∈ Icc 1 1.5 by norm_num)
  rw [loss_mid (by norm_num),after (by norm_num) le_rfl] at h
  norm_num [cut] at h ⊢
  exact h

theorem specialB (i : Bool) : fits (hill i) 4.7 411 := by
  have h := route i (show (1.35:ℝ) ∈ Icc 1 1.5 by norm_num)
  rw [loss_mid (by norm_num),after (by norm_num) (show (1.25:ℝ) ≤ 1.35 by norm_num),
    cut_off i (.inr le_rfl)] at h
  norm_num at h ⊢
  exact h

theorem valley (i : Bool) (x : ℝ) : hill i (x,0) ≤ 400 := by
  simp only [hill,at3R]
  linarith [edge_le x]

theorem pass_eq {f : Plane → ℝ} (hf : Admissible f) (he : ∀ x, f (x,0) ≤ 400)
    (hc : fits f d 400) : bestPass f = 400 := by
  have ha := Readings.on_foot (floor_of_budget hf (fits_iff.mp hc))
  norm_num at ha
  refine le_antisymm (csSup_le (floors_nonempty hf) ?_) (le_csSup (floors_bdd f) ha)
  rintro a ⟨X,Y,hw,h⟩
  have hy : (0:ℝ) ∈ Icc (Y (-1)) (Y 1) := by
    rw [hw.2.2.2.1,hw.2.2.2.2.2.1]
    norm_num
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) hw.2.1 hy
  have hh := h t ht
  rw [ht'] at hh
  exact hh.trans (he _)

theorem pass (i : Bool) : bestPass (hill i) = 400 :=
  pass_eq (admissible i) (valley i) (cheap i)

end Climb
