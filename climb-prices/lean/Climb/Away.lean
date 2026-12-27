import Climb.Corner
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
open Water Water.Detour Detours
open Detours.Descent (fits Can fits_iff Account)
namespace Climb.Map


variable {x y u v d a b s t c r M η : ℝ} {f g : Plane → ℝ} {k : ℕ} {i j : Bool}
variable {N : Ruler} {p q z : Plane}

open Climb.Ring

theorem rear (hp : Patch x y) : y < -1/3 := by
  by_contra! h
  have hh : |y| ≤ |(1:ℝ)/3| := by
    rw [abs_of_neg (by linarith [hp.2.1] : y < 0),abs_of_pos (by norm_num : (0:ℝ) < 1/3)]
    linarith
  linarith [long_shift hh,third,hp.2.2.2.1]

/-- Two lower estimates from the axis and diagonal supporting lines of the norm. -/
theorem detour (N : Ruler) (hx : 0.95 ≤ u) (hy : 7/3 ≤ |y|) (hu : 2 ≤ u+|x|) :
    quick N + 0.055 ≤ u + N.norm x y := by
  have h₁ : 0.95+7/3 ≤ u+N.norm x y := add_le_add hx (hy.trans (N.vert _ _))
  have hp := mul_le_mul_of_nonneg_left (show 2-u+7/3 ≤ |x|+|y| by linarith)
    (by linarith [N.diag_range.1] : 0 ≤ N.diag)
  have h₂ : 0.95 + 203/120*N.diag ≤ u+N.norm x y := by
    linarith [N.diagonal x y,mul_nonneg (sub_nonneg.mpr N.diag_range.2) (sub_nonneg.mpr hx)]
  unfold quick
  linarith

theorem cost_patch (N : Ruler) (hp : Patch x (1+y) ∨ Patch x (1-y)) :
    quick N + 0.055 ≤ N.step P (x,y) + N.step (x,y) Q := by
  simp only [Ruler.step]
  rcases hp with hs|hn
  · have hu := N.horiz (-1-x) (-1-y)
    apply detour
    · linarith [(abs_lt.mp hs.1).1,neg_le_abs (-1-x)]
    · linarith [rear hs,neg_le_abs (y-1)]
    linarith [neg_le_abs (-1-x),neg_le_abs (x-1)]
  rw [add_comm (N.norm (-1-x) (-1-y))]
  have hu := N.horiz (x-1) (y-1)
  apply detour
  · linarith [(abs_lt.mp hn.1).2,neg_le_abs (x-1)]
  · linarith [rear hn,neg_le_abs (-1-y)]
  linarith [neg_le_abs (-1-x),neg_le_abs (x-1)]

theorem both_bounds (he : Small η) {T : Journey N P Q d} (hb : billedR (land k η i) T c)
    (hs : s ∈ Icc (0:ℝ) d) (h : land k η i (T.go s) ≠ land k η j (T.go s)) :
    quick N + 0.055 ≤ d ∧ 412 - 106*η ≤ c := by
  have hs' : 2*s ∈ Icc (0:ℝ) (2*d) := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have eq : T.slow.go (2*s) = T.go s := by simp only [Journey.slow,show 2*s/2=s by ring]
  refine ⟨?_,(price_floor he (T.equiv.mp hb) hs' (j := j) (by rw [eq];exact h)).2⟩
  have hh := (patches he (show land k η i ((T.go s).1,(T.go s).2) ≠
    land k η j ((T.go s).1,(T.go s).2) from h)).1
  have hd := add_le_add (T.speed 0 s hs.1) (T.speed s d hs.2)
  rw [T.start,T.stop,sub_zero,add_sub_cancel] at hd
  exact (cost_patch N (hh.imp And.right And.right)).trans hd

end Climb.Map
