import Paired.NoExtra
/-! In each vertical column the three upper subarcs and the slower
lower subarc add up to three copies of the entire climb. -/
noncomputable section
open Set Filter Topology Real MeasureTheory TwoSummits
open scoped ENNReal
namespace Paired
open Sard

theorem read_mass {f g : ℝ → ℝ} {a b p d u v : ℝ} (E : Set ℝ)
    (hd : d ≠ 0) (he : EqOn f (fun y => g ((y-p)/d)) (Icc a b))
    (hi : ∀ y, y ∈ Icc a b ↔ (y-p)/d ∈ Icc u v) :
    mass f E a b = ENNReal.ofReal |d| * mass g E u v := by
  let S := Icc u v ∩ g ⁻¹' E
  have h : Icc a b ∩ (fun y => g ((y-p)/d)) ⁻¹' E =
      (fun y => y + -p) ⁻¹' ((fun t => d⁻¹*t) ⁻¹' S) := by
    ext y
    simp only [S,mem_inter_iff,mem_preimage,hi y,div_eq_inv_mul,sub_eq_add_neg]
  rw [mass_congr he]
  unfold mass
  rw [h,measure_preimage_add_right,Real.volume_preimage_mul_left (inv_ne_zero hd),inv_inv]

namespace Layout
variable {S : Set ℝ} (B : Layout S) (s w : S) (x : ℝ) (E : Set ℝ)

def flat (u : ℝ) := filled B.k 0 (B.H u) x

theorem later_track {y : ℝ} (hy : y ∈ Icc B.a (B.l s) ∨ y ∈ Icc (B.r s) B.d) :
    track y = 0 := by
  have hl : B.l s ≤ 1/4 := by unfold l Slide.left;linarith [(B.ht s).1]
  have hr : 3/2 ≤ B.r s := by unfold r Slide.right;linarith [B.short',(B.ht s).2]
  rcases hy with ⟨ha,hh⟩|⟨ha,hh⟩
  · exact track_off (B.az.le.trans ha) (by linarith [neg_le_abs (y-1)])
  exact track_off (by linarith) (by linarith [le_abs_self (y-1)])

theorem mass_down :
    mass (column (B.terrain s) x) E B.a (B.b s) =
      mass (B.flat x) E (B.t s) B.L := by
  have h := read_mass (f := column (B.terrain s) x) (g := B.flat x)
    (a := B.a) (b := (B.b s)) (p := B.L+B.a) (d := -1)
    (u := B.t s) (v := B.L) E (by norm_num)
    (by
      intro y hy
      rw [column,B.formula,B.later_track s (Or.inl ⟨hy.1,hy.2.trans (B.bl s)⟩),← B.part_down s hy]
      dsimp only [flat]
      congr 2
      ring)
    (by
      intro y
      unfold b
      rw [mem_Icc,mem_Icc]
      constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith)
  norm_num at h
  exact h

theorem mass_up :
    mass (column (B.terrain s) x) E (B.b s) (B.l s) =
      mass (B.flat x) E (B.t s) B.L := by
  have h := read_mass (f := column (B.terrain s) x) (g := B.flat x)
    (a := (B.b s)) (b := (B.l s)) (p := B.b s-B.t s) (d := 1)
    (u := B.t s) (v := B.L) E (by norm_num)
    (by
      intro y hy
      rw [column,B.formula,B.later_track s (Or.inl ⟨(B.ab s).trans hy.1,hy.2⟩),← B.part_up s hy]
      dsimp only [flat]
      congr 2
      ring)
    (by
      intro y
      rw [B.left_length s]
      rw [mem_Icc,mem_Icc]
      constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith)
  norm_num at h
  exact h

theorem mass_rear :
    mass (column (B.terrain s) x) E (B.r s) (B.e s) =
      mass (B.flat x) E (B.t s) B.L := by
  have h := read_mass (f := column (B.terrain s) x) (g := B.flat x)
    (a := (B.r s)) (b := (B.e s)) (p := B.L+B.r s) (d := -1)
    (u := B.t s) (v := B.L) E (by norm_num)
    (by
      intro y hy
      rw [column,B.formula,B.later_track s (Or.inr ⟨hy.1,hy.2.trans (B.ed s)⟩),← B.part_rear s hy]
      dsimp only [flat]
      congr 2
      ring)
    (by
      intro y
      rw [B.rear_length s]
      rw [mem_Icc,mem_Icc]
      constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith)
  norm_num at h
  exact h

theorem mass_slow :
    mass (column (B.terrain s) x) E (B.e s) B.d =
      3 * mass (B.flat x) E 0 (B.t s) := by
  have h := read_mass (f := column (B.terrain s) x) (g := B.flat x)
    (a := (B.e s)) (b := B.d) (p := B.d) (d := -3)
    (u := 0) (v := B.t s) E (by norm_num)
    (by
      intro y hy
      rw [column,B.formula,B.later_track s (Or.inr ⟨(B.re s).trans hy.1,hy.2⟩),← B.part_slow s hy]
      dsimp only [flat]
      congr 2
      ring)
    (by
      intro y
      unfold e
      rw [mem_Icc,mem_Icc]
      constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith)
  norm_num at h
  exact h

def side (u : ℝ) := filled B.k (spot u) (Slide.hilltop B.M u) x

theorem side_cont : Continuous (B.side x) := by
  have hl := spot_smooth.continuous
  have hh := (Slide.hilltop_smooth B.M).continuous
  have ht := taper_smooth.continuous
  unfold side filled
  fun_prop

theorem far_law : mass (column (B.terrain s) x) E (B.l s) (B.r s) =
    mass (B.side x ∘ Slide.radius (B.t s)) E (B.l s) (B.r s) := by
  apply mass_congr
  intro y hy
  have hh := B.az.le.trans ((B.al s).trans hy.1)
  rw [column,B.formula,B.track_follows s hh,← B.part_far s hy,
    Function.comp_apply,side,Slide.radius,Slide.hilltop_even]
  rfl

theorem col_continuous : Continuous (column (B.terrain s) x) :=
  col_cont (B.admissible s).smooth.continuous x

theorem fixed_left : EqOn (column (B.terrain s) x) (column (B.terrain w) x) (Icc (-2) B.a) := by
  intro y hy
  rw [column,column,B.formula,B.formula]
  rcases le_total y (-1) with h|h
  · rw [← B.part_near s ⟨hy.1,h⟩,← B.part_near w ⟨hy.1,h⟩]
  rw [← B.part_slope s ⟨h,hy.2⟩,← B.part_slope w ⟨h,hy.2⟩]

theorem fixed_right :
    EqOn (column (B.terrain s) x) (column (B.terrain w) x) (Icc B.d 2) := by
  intro y hy
  rw [column,column,B.formula,B.formula,← B.part_tail s hy,← B.part_tail w hy]

theorem total (hE : MeasurableSet E) :
    mass (column (B.terrain s) x) E (-2) 2 =
      mass (column (B.terrain s) x) E (-2) B.a +
      mass (column (B.terrain s) x) E B.d 2 +
      mass (B.side x ∘ Slide.radius (B.t s)) E (B.l s) (B.r s) +
      3 * mass (B.flat x) E 0 B.L := by
  have hc := B.col_continuous s x
  have hf : Continuous (B.flat x) := by
    have hh := B.H_smooth.continuous
    unfold flat filled
    fun_prop
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,_,_,_,_⟩ := B.cuts s
  rw [mass_split (a := -2) (b := B.a) (c := 2) hc hE (by linarith) (by linarith),
    mass_split (a := B.a) (b := B.b s) (c := 2) hc hE h₂ (by linarith),
    mass_split (a := B.b s) (b := B.l s) (c := 2) hc hE h₃ (by linarith),
    mass_split (a := B.l s) (b := B.r s) (c := 2) hc hE h₄.le (by linarith),
    mass_split (a := B.r s) (b := B.e s) (c := 2) hc hE h₅ (by linarith),
    mass_split (a := B.e s) (b := B.d) (c := 2) hc hE h₆ h₇.le,
    B.mass_down,B.mass_up,B.far_law,B.mass_rear,B.mass_slow,
    mass_split hf hE (B.ht s).1 (B.ht s).2]
  ring

theorem columns : Columns (B.terrain s) (B.terrain w) := by
  intro x _ E hE
  have hh : mass (B.side x ∘ Slide.radius (B.t s)) E (B.l s) (B.r s) =
      mass (B.side x ∘ Slide.radius (B.t w)) E (B.l w) (B.r w) :=
    Slide.survey_mass (B.good s) (B.good w) (B.side_cont x) hE
  rw [B.total s x E hE,B.total w x E hE,mass_congr (B.fixed_left s w x),
    mass_congr (B.fixed_right s w x),hh]

end Layout
end Paired
