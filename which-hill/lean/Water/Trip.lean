import Water.Walk
import Mathlib.Topology.EMetricSpace.BoundedVariation

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Water.Detour
open Paired Paired.Sard

/-! Work at unit map speed in the sum of absolute coordinate differences.
The same budget bounds Euclidean map length. Time is real and the clock
may be held still. Neither a shortest path nor a best pass is assumed. -/

def span (p q : Plane) := |p.1-q.1|+|p.2-q.2|
def dry (f : Plane → ℝ) (a : ℝ) := {p ∈ frame | a ≤ f p}
abbrev P : Plane := (-1,-1)
abbrev Q : Plane := (1,1)

structure Trip (K : Set Plane) (p q : Plane) (d : ℝ) where
  go : ℝ → Plane
  nonneg : 0 ≤ d
  start : go 0 = p
  stop : go d = q
  inside : ∀ t : ℝ, go t ∈ K
  speed : ∀ s t : ℝ, s ≤ t → span (go s) (go t) ≤ t-s

def crosses (f : Plane → ℝ) (a d : ℝ) := Nonempty (Trip (dry f a) P Q d)

variable {K J : Set Plane} {p q r : Plane} {s t d e a b c : ℝ} {f : Plane → ℝ}

theorem span_nn (p q : Plane) : 0 ≤ span p q := add_nonneg (abs_nonneg _) (abs_nonneg _)
theorem span_symm (p q : Plane) : span p q = span q p := by
  unfold span;rw [abs_sub_comm p.1,abs_sub_comm p.2]
@[simp] theorem span_self (p : Plane) : span p p = 0 := by simp [span]
theorem span_zero : span p q = 0 ↔ p = q := by
  rw [span,add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _),abs_eq_zero,
    abs_eq_zero,sub_eq_zero,sub_eq_zero,Prod.ext_iff]

theorem metric_le (p q : Plane) : dist p q ≤ span p q := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,span]
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

theorem span_le (p q : Plane) : span p q ≤ 2*dist p q := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,span,two_mul]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

theorem span_tri (p q r : Plane) : span p r ≤ span p q + span q r := by
  unfold span
  linarith [abs_sub_le p.1 q.1 r.1,abs_sub_le p.2 q.2 r.2]

namespace Trip

variable (T : Trip K p q d) (U : Trip K q r e)

theorem bound (s t : ℝ) : span (T.go s) (T.go t) ≤ |s-t| := by
  rcases le_total s t with h|h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]; exact T.speed s t h
  rw [span_symm,abs_of_nonneg (sub_nonneg.mpr h)]
  exact T.speed t s h

theorem lipschitz : LipschitzWith 1 T.go := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,Real.dist_eq]
  exact (metric_le _ _).trans (T.bound x y)

include T in
theorem cost : span p q ≤ d := by
  simpa only [T.start,T.stop,sub_zero] using T.speed 0 d T.nonneg

def join : Trip K p r (d+e) where
  go t := if t ≤ d then T.go t else U.go (t-d)
  nonneg := add_nonneg T.nonneg U.nonneg
  start := by rw [if_pos T.nonneg,T.start]
  stop := by
    split
    next h =>
      have he : e = 0 := by linarith [U.nonneg]
      subst e
      rw [add_zero,T.stop,← U.stop,U.start]
    rw [add_sub_cancel_left,U.stop]
  inside := by intro t;split;exact T.inside _;exact U.inside _
  speed := by
    intro x y h
    by_cases hy : y ≤ d
    · rw [if_pos hy,if_pos (h.trans hy)]
      exact T.speed x y h
    rw [if_neg hy]
    split
    next hx =>
      have h₁ := T.speed x d hx
      have h₂ := U.speed 0 (y-d) (by linarith)
      rw [T.stop] at h₁
      rw [U.start] at h₂
      exact (span_tri _ q _).trans (by linarith)
    exact (U.speed _ _ (sub_le_sub_right h d)).trans (by linarith)

def slice (h : a ≤ b) : Trip K (T.go a) (T.go b) (b-a) where
  go t := T.go (a+t)
  nonneg := sub_nonneg.mpr h
  start := by simp
  stop := by simp
  inside := fun _ => T.inside _
  speed := fun x y hxy =>
    (T.speed (a+x) (a+y) (by linarith)).trans_eq (by ring : a+y-(a+x) = y-x)

end Trip


def rest (h : p ∈ K) (hd : 0 ≤ d) : Trip K p p d where
  go := fun _ => p
  nonneg := hd
  start := rfl
  stop := rfl
  inside _ := h
  speed _ _ h' := by rw [span_self];exact sub_nonneg.mpr h'

theorem slow (T : Trip K p q d) (he : d ≤ e) : Nonempty (Trip K p q e) := by
  have hq : q ∈ K := T.stop ▸ T.inside d
  have h : Nonempty (Trip K p q (d+(e-d))) := ⟨T.join (rest hq (sub_nonneg.mpr he))⟩
  rwa [add_sub_cancel] at h

/-- Time may stop. Any continuous account covering all increments
can be used as a new clock, including a cumulative variation. -/
theorem clock {γ : ℝ → Plane} {v : ℝ → ℝ} (h : a ≤ b)
    (hi : ∀ t ∈ Icc a b, γ t ∈ K) (hc : ContinuousOn v (Icc a b))
    (hd : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → span (γ s) (γ t) ≤ v t-v s) :
    Nonempty (Trip K (γ a) (γ b) (v b-v a)) := by
  have ha := left_mem_Icc.mpr h
  have hb := right_mem_Icc.mpr h
  have hn : 0 ≤ v b-v a := (span_nn _ _).trans (hd a ha b hb h)
  let u : ℝ → ℝ := fun t => projIcc 0 (v b-v a) hn t
  have hu (t : ℝ) : u t+v a ∈ Icc (v a) (v b) := by
    have hh : u t ∈ Icc (0:ℝ) (v b-v a) := (projIcc _ _ hn t).property
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  have he (t : ℝ) : ∃ s ∈ Icc a b, v s = u t+v a := intermediate_value_Icc h hc (hu t)
  choose w hw hv using he
  refine ⟨⟨γ ∘ w,hn,?_,?_,fun t => hi _ (hw t),?_⟩⟩
  · have hx := hd a ha _ (hw 0) (hw 0).1
    rw [hv,show u 0 = 0 by simp [u,projIcc,hn],zero_add,sub_self] at hx
    exact (span_zero.mp (hx.antisymm (span_nn _ _))).symm
  · have hx := hd _ (hw _) b hb (hw (v b-v a)).2
    rw [hv,show u (v b-v a) = v b-v a by simp [u,projIcc,hn],sub_add_cancel,sub_self] at hx
    exact span_zero.mp (hx.antisymm (span_nn _ _))
  intro s t hst
  have hl : |u t-u s| ≤ t-s := by
    have ht := (LipschitzWith.projIcc hn).dist_le_mul t s
    rw [Subtype.dist_eq,Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hst),
      NNReal.coe_one,one_mul] at ht
    exact ht
  simp only [Function.comp_apply]
  rcases le_total (w s) (w t) with hi|hi
  · have he := hd _ (hw s) _ (hw t) hi
    rw [hv,hv,add_sub_add_right_eq_sub] at he
    exact he.trans ((le_abs_self _).trans hl)
  rw [span_symm]
  have he := hd _ (hw t) _ (hw s) hi
  rw [hv,hv,add_sub_add_right_eq_sub] at he
  rw [abs_sub_comm] at hl
  exact he.trans ((le_abs_self _).trans hl)

end Water.Detour
