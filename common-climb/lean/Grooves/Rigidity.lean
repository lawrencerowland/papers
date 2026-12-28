import Grooves.Flat
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

open Route
variable {M N : Ruler} {x y t a b : ℝ}

theorem diag_positive (N : Ruler) : 0 < N.diag := by linarith [N.diag_range.1]

theorem flat_of_unequal (hy : 0 ≤ y) (hxy : y < x)
    (h : 2*N.norm x y = N.diag*(x+y)) : Flat N := by
  have hp : 0 < x+y := by linarith
  let e := (x-y)/(x+y)
  have he : e ∈ Ioc (0:ℝ) 1 :=
    ⟨div_pos (by linarith) hp,(div_le_iff₀ hp).mpr (by linarith)⟩
  refine ⟨e,he,?_⟩
  have ha : (x+y)/2*(1+e) = x := by unfold e;field_simp;ring
  have hb : (x+y)/2*(1-e) = y := by unfold e;field_simp;ring
  apply mul_left_cancel₀ (by linarith : (x+y)/2 ≠ 0)
  rw [← N.scale _ (by linarith),ha,hb]
  linarith

theorem signed_diagonal (N : Ruler) (x y : ℝ) :
    N.diag*(x+y) ≤ 2*N.norm x y :=
  (mul_le_mul_of_nonneg_left (add_le_add (le_abs_self _) (le_abs_self _)) (diag_positive N).le).trans
    (N.diagonal x y)

theorem rigid_equality (hn : ¬ Flat N) (h : 2*N.norm x y = N.diag*(x+y)) :
    x = y := by
  have hu : |x|+|y| ≤ x+y := by
    apply le_of_mul_le_mul_left _ (diag_positive N)
    exact (N.diagonal x y).trans_eq h
  rcases lt_trichotomy x y with ha|ha|ha
  · have hx : 0 ≤ x := by linarith [le_abs_self y,abs_nonneg x]
    exact (hn (flat_of_unequal hx ha (by rw [N.swap,h,add_comm]))).elim
  · exact ha
  have hy : 0 ≤ y := by linarith [le_abs_self x,abs_nonneg y]
  exact (hn (flat_of_unequal hy ha h)).elim

theorem rigid (hn : ¬ Flat N) (T : Journey N P Q (N.step P Q)) (ht : t ∈ Icc 0 (N.step P Q)) :
    T.go t = (t/N.diag-1,t/N.diag-1) := by
  let x := (T.go t).1
  let y := (T.go t).2
  have hl := T.speed 0 t ht.1
  have hr := T.speed t (N.step P Q) ht.2
  rw [T.start,sub_zero,N.step_comm] at hl
  rw [T.stop,N.step_comm] at hr
  conv at hr => rhs;rw [base_distance]
  change N.norm (x- -1) (y- -1) ≤ t at hl
  change N.norm (1-x) (1-y) ≤ 2*N.diag-t at hr
  have h₁ := signed_diagonal N (x- -1) (y- -1)
  have h₂ := signed_diagonal N (1-x) (1-y)
  have he : x- -1 = y- -1 := rigid_equality hn (by linarith)
  have hx : x+1 = t/N.diag := (eq_div_iff (diag_positive N).ne').mpr (by
    have hz : (x- -1)*N.diag = (y- -1)*N.diag := congrArg (fun z => z*N.diag) he
    linarith)
  refine Prod.ext ?_ ?_
  · change x = _
    linarith
  change y = _
  linarith

end Sharp
end Grooves
