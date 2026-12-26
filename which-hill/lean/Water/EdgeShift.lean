import Water.Metres

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.LocalView
open Paired Paired.Sard

open Last SixCases
open Thread (finiteAt)
open Together (both)

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


/-! Two ridge motions which agree on the last rows. Farther up,
translate the narrow raised bump smoothly inside the flat part of
each row. The translation can die away before the taper starts. -/

def share (P Q : RowLaw) : Prop :=
  ∃ r > (0:ℝ), ∀ y < r, P.centre y = Q.centre y
def delta (P Q : RowLaw) (y : ℝ) := Q.centre y - P.centre y
def weight (x : ℝ) := S (2-2*x^2)
def moved (P Q : RowLaw) (p : Plane) : Plane :=
  (p.1 + weight p.1 * delta P Q p.2,p.2)

variable {P Q : RowLaw}

theorem share.symm (h : share P Q) : share Q P := by
  obtain ⟨r,hr,hh⟩ := h
  exact ⟨r,hr,fun y hy => (hh y hy).symm⟩

theorem diff_shift (h : share P Q) : ContDiff ℝ ∞ (delta P Q) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · subst y
    obtain ⟨r,hr,hh⟩ := h
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hr] with z hz
    exact sub_eq_zero.mpr (hh _ hz).symm
  exact (Q.centre_limit _ hy).sub (P.centre_limit _ hy)

theorem diff_moved (h : share P Q) : ContDiff ℝ ∞ (moved P Q) := by
  have hd := diff_shift h
  unfold moved weight
  fun_prop

theorem delta_early (h : share P Q) (hy : y ≤ 0) : delta P Q y = 0 := by
  obtain ⟨r,hr,hh⟩ := h
  exact sub_eq_zero.mpr (hh _ (hy.trans_lt hr)).symm

theorem delta_late (P Q : RowLaw) (hy : 1/64 ≤ y) : delta P Q y = 0 := by
  rw [delta,← Q.row,← P.row,east_fixed _ hy,east_fixed _ hy,sub_self]

theorem small (P : RowLaw) (hy : y ≤ 1/64) : |P.centre y| ≤ 1/8 := by
  rw [← P.row];exact east_small _ (by linarith)

theorem shift_bound (P Q : RowLaw) (x y : ℝ) : |weight x * delta P Q y| ≤ 1/4 := by
  rw [abs_mul,abs_of_nonneg (show 0 ≤ weight x from smoothTransition.nonneg _)]
  refine le_trans (mul_le_of_le_one_left (abs_nonneg _) (smoothTransition.le_one _)) ?_
  rcases le_total (1/64) y with h|h
  · rw [delta_late P Q h,abs_zero];norm_num
  exact (abs_sub ..).trans (by linarith [small P h,small Q h])

theorem still (P Q : RowLaw) (hx : 1 ≤ |x|) (y : ℝ) : moved P Q (x,y) = (x,y) := by
  have he : 2-2*x^2 ≤ 0 := by nlinarith [sq_abs x]
  simp only [moved,weight,smoothTransition.zero_of_nonpos he,zero_mul,add_zero]

theorem moved_in (P Q : RowLaw) : MapsTo (moved P Q) frame frame := by
  rintro ⟨x,y⟩ he
  rcases le_total 1 |x| with hx|hx
  · rwa [still P Q hx]
  rw [← square_eq] at he ⊢
  refine ⟨?_,he.2⟩
  have hh := abs_le.mp (shift_bound P Q x y)
  change x+weight x*delta P Q y ∈ strip
  constructor <;> linarith [abs_le.mp hx]

theorem bump_zero (hx : 1/4 ≤ |x|) (hy : |y| ≤ 1/8) : bump (x-y) = 0 := by
  have hh : 1/8 ≤ |x-y| := by linarith [abs_sub_abs_le_abs_sub x y]
  apply smoothTransition.zero_of_nonpos
  nlinarith [sq_abs (x-y)]

theorem moved_bump (P Q : RowLaw) (x : ℝ) (hy : y ≤ 1/64) :
    bump (x+weight x*delta P Q y-Q.centre y) = bump (x-P.centre y) := by
  rcases le_total |x| (1/2) with hx|hx
  · have h : weight x = 1 := smoothTransition.one_of_one_le
      (by nlinarith [sq_abs x,abs_nonneg x])
    rw [h,one_mul,delta,show x+(Q.centre y-P.centre y)-Q.centre y = x-P.centre y by ring]
  have hh : 1/4 ≤ |x+weight x*delta P Q y| := by
    have he := abs_sub_abs_le_abs_sub x (-(weight x*delta P Q y))
    rw [abs_neg,sub_neg_eq_add] at he
    linarith [shift_bound P Q x y]
  rw [bump_zero hh (small Q hy),bump_zero (by linarith : 1/4 ≤ |x|) (small P hy)]


theorem exact_height (h : share P Q) (p : Plane) : Q.bank (moved P Q p) = P.bank p := by
  obtain ⟨x,y⟩ := p
  by_cases he : y ≤ 0
  · rw [show moved P Q (x,y) = (x,y) by simp [moved,delta_early h he],
      RowLaw.bank,RowLaw.bank,left_side _ _ he,left_side _ _ he]
  have hp := le_of_not_ge he
  by_cases ht : 1/64 ≤ y
  · rw [show moved P Q (x,y) = (x,y) by simp [moved,delta_late P Q ht],
      RowLaw.bank,RowLaw.bank,right_side _ _ hp,right_side _ _ hp,east_fixed _ ht,east_fixed _ ht]
  have hk : taper (x+weight x*delta P Q y) = taper x := by
    rcases le_total 1 |x| with hx|hx
    · exact congrArg (fun z : Plane => taper z.1) (still P Q hx y)
    rw [taper_full (by linarith [abs_add_le x (weight x*delta P Q y),shift_bound P Q x y] :
      |x+weight x*delta P Q y| ≤ 8/5),taper_full (by linarith : |x| ≤ 8/5)]
  simp only [moved,RowLaw.bank]
  rw [right_side _ _ hp,right_side _ _ hp,Q.row,P.row,hk,moved_bump P Q x (le_of_not_ge ht)]

end Water.LocalView
