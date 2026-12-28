import Grooves.Saving
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

open Route
namespace Splice
variable {d r t L s b : ℝ} {p q v : Plane} {f g : Plane → ℝ}

/-- Oppositely crossed displacements avoid division by d or a speed equality. -/
theorem crossing_vectors (T U : Journey euclidean P Q d) (ht : t ∈ Icc 0 d) :
    ((T.go t).1+1+(1-(U.go t).1))^2+((T.go t).2+1+(1-(U.go t).2))^2 ≤ d^2 := by
  have hT := T.speed 0 t ht.1
  rw [T.start,sub_zero,euclidean.step_comm] at hT
  have hU := U.speed t d ht.2
  rw [U.stop,euclidean.step_comm] at hU
  have he := (euclidean.triangle ((T.go t).1-P.1) ((T.go t).2-P.2)
    (Q.1-(U.go t).1) (Q.2-(U.go t).2)).trans (add_le_add hT hU)
  rw [add_sub_cancel] at he
  simp only [P,Q,euclidean,sub_neg_eq_add] at he
  exact (Real.sqrt_le_iff.mp he).2

theorem separation (T U : Journey euclidean P Q d) (ht : t ∈ Icc 0 d) :
    euclidean.step (T.go t) (U.go t) ≤ √(d^2-8) := by
  apply Real.sqrt_le_sqrt
  linarith only [crossing_vectors T U ht,crossing_vectors U T ht]

theorem chord (hp : p ∈ frame) (hq : q ∈ frame) (hr : euclidean.step p q ≤ r) :
    Nonempty (Journey euclidean p q r) := by
  by_cases hz : 0 < r
  · let γ (x : ℝ) : Plane := ((1-x)*p.1+x*q.1,(1-x)*p.2+x*q.2)
    have hi (x) (hx : x ∈ Icc (0:ℝ) 1) : γ x ∈ frame :=
      frame_convex hp hq (sub_nonneg.mpr hx.2) hx.1 (by ring)
    have hs (x y : ℝ) : euclidean.step (γ x) (γ y) ≤ r*|x-y| := by
      apply le_trans _ (mul_le_mul_of_nonneg_right hr (abs_nonneg _))
      have h (a b : ℝ) : (1-x)*a+x*b-((1-y)*a+y*b) = (y-x)*(a-b) := by ring
      simp only [γ,Ruler.step,euclidean,h,mul_pow,← mul_add]
      rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_sub_comm y,mul_comm]
    obtain ⟨W,_⟩ := fixed_segment hz hi hs (p:=p) (q:=q) (by simp [γ]) (by simp [γ])
    exact ⟨W⟩
  have hz' : r ≤ 0 := le_of_not_gt hz
  have he : p = q := by
    apply Prod.ext
    · exact sub_eq_zero.mp (abs_nonpos_iff.mp ((euclidean.horiz _ _).trans (hr.trans hz')))
    exact sub_eq_zero.mp (abs_nonpos_iff.mp ((euclidean.vert _ _).trans (hr.trans hz')))
  refine ⟨⟨fun _ => p,(abs_nonneg _).trans ((euclidean.horiz _ _).trans hr),
    rfl,he,fun _ => hp,?_⟩⟩
  intro x y h
  simp only [Ruler.step,sub_self,euclidean.axis,abs_zero]
  exact sub_nonneg.mpr h

end Splice

end Sharp
end Grooves
