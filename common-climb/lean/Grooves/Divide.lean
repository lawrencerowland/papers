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

/-- A savings profile made from an arbitrary feasible account has no upward jumps. -/
theorem profile (T : Journey euclidean P Q d) (hf : Admissible f) (hc : SlopeCap f L)
    (hw : Account (f ∘ T.go) 0 d b) (hs : 2*s ≤ L*d/2-b) :
    ∃ z : ℝ → ℝ, z 0 = 0 ∧ 2*s ≤ z d ∧
      (∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ d → z y-z x ≤ L*(y-x)) ∧
      ∀ t : ℝ, ∀ ht : t ∈ Icc 0 d, (s ≤ z t → saves (head T ht) f L s) ∧
        (z t ≤ s → saves (tail T ht) f L s) := by
  obtain ⟨w,hb,ha⟩ := hw
  let z := fun x => (L*x+f P-f (T.go x))/2-(w x-w 0)
  have he : f P = f Q := hf.left.trans hf.right.symm
  have hn : 2*s ≤ z d := by
    unfold z
    rw [T.stop]
    linarith
  refine ⟨z,by simp [z,T.start],hn,?_,?_⟩
  · intro x y hx hxy hy
    have hu := (abs_le.mp ((hc.2 _ (T.inside x) _ (T.inside y)).trans
      (mul_le_mul_of_nonneg_left (T.speed _ _ hxy) hc.1))).2
    unfold z
    linarith [(ha x y hx hxy hy).1]
  intro t ht
  constructor
  · intro ht'
    refine ⟨w,?_,fun x y hx hxy hy => ha x y hx hxy (hy.trans ht.2)⟩
    unfold z at ht'
    linarith
  intro ht'
  refine ⟨fun x => w (t+x),?_,?_⟩
  · simp only [add_sub_cancel,add_zero]
    unfold z at ht'
    linarith
  intro x y hx hxy hy
  exact ha (t+x) (t+y) (by linarith [ht.1]) (by linarith) (by linarith)

/-- Cut one profile at half the guaranteed saving. The other determines the order. -/
theorem either_order (T U : Journey euclidean P Q d) (hf : Admissible f) (hg : Admissible g)
    (hc : SlopeCap f L) (hk : SlopeCap g L) (hT : Account (f ∘ T.go) 0 d b)
    (hU : Account (g ∘ U.go) 0 d b) (hs : 2*s ≤ L*d/2-b) (hp : 0 ≤ s) :
    ∃ t : ℝ, ∃ ht : t ∈ Icc 0 d,
      (saves (head T ht) f L s ∧ saves (tail U ht) g L s) ∨
      (saves (head U ht) g L s ∧ saves (tail T ht) f L s) := by
  obtain ⟨z,hz,hz',hzl,hzp⟩ := profile T hf hc hT hs
  obtain ⟨w,_,_,_,hwp⟩ := profile U hg hk hU hs
  obtain ⟨t,ht,he⟩ := cross z T.nonneg (by linarith [necessary hf hc] : 0 < L)
    (hz.trans_le hp) (by linarith) hzl
  refine ⟨t,ht,?_⟩
  rcases le_total (w t) s with h|h
  · exact Or.inl ⟨(hzp _ ht).1 he.ge,(hwp _ ht).2 h⟩
  exact Or.inr ⟨(hwp _ ht).1 h,(hzp _ ht).2 he.le⟩

end Splice

end Sharp
end Grooves
