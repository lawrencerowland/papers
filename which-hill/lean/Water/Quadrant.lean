import Water.NoBill

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Thread
open Paired Paired.Sard

open Last

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}


open Detour

def optimum (f : Plane → ℝ) :=
  ∃ X Y, Walk X Y ∧ (∀ t ∈ times, 400 ≤ f (X t,Y t)) ∧
    Within (fun t => f (X t,Y t)) 400 ∧ ContDiff ℝ ∞ (fun t => (X t,Y t))

theorem straight : optimum (terrain 99) := by
  rw [still le_rfl]
  let W := wrap.thenMap across
  change optimum (raw 0 ∘ W.map)
  have hs : ContDiff ℝ ∞ (fun t => (quiet t,id t)) := by unfold quiet west;fun_prop
  refine ⟨_,_,W.flip.walk footpath,?_,?_,W.backward.comp hs⟩
  · intro t ht
    simp only [Function.comp_apply,Wrap.Warp.flip,Prod.mk.eta,Homeomorph.apply_symm_apply,
      id,quiet_level]
    exact bridge ht
  intro n τ hm ha hb
  let f := fun i => level (min (τ i) 0)
  have hr (i : ℕ) (hi : i ≤ n) : τ i ∈ times :=
    ⟨ha ▸ hm (Nat.zero_le i),hb ▸ hm hi⟩
  refine le_trans (b := ∑ i ∈ Finset.range n, (f i - f (i+1))) ?_ ?_
  · apply Finset.sum_le_sum
    intro i hi
    have ht := Finset.mem_range.mp hi
    simp only [Function.comp_apply,Wrap.Warp.flip,Prod.mk.eta,Homeomorph.apply_symm_apply,
      id,quiet_level]
    exact tail_drop (hr i ht.le) (hr _ ht) (hm (Nat.le_succ i))
  rw [Finset.sum_range_sub']
  norm_num [f,ha,hb]

theorem crossing_iff (u : ℝ) : 400 ∈ floors (terrain u) ↔ u ≤ 199/2 :=
  (continuous_iff u).trans (dial u)

theorem optimal_in_case (hu : 199/2 ≤ u) (d : ℝ) :
    feasible (terrain u) d ↔ 400 < d := by
  have h : 1/2 ≤ gain u := le_of_not_gt (fun h => hu.not_gt ((dial_lt u).mp h))
  exact strictly_more (by linarith) d

/-- A single smooth family with one common survey, two fixed tops,
one fixed pass, and four different answers about a walk at the pass. -/
theorem four_results :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => terrain p.1 p.2) ∧
    (∀ u, Admissible (terrain u) ∧ link (terrain u) 400 ∧ bestPass (terrain u) = 400 ∧
      (400 ∈ floors (terrain u) ↔ u ≤ 199/2) ∧
      (finiteAt (terrain u) 400 ↔ u < 199/2) ∧
      ((∃ d, crosses (terrain u) 400 d) ↔ u < 199/2)) ∧
    (∀ u v, same (terrain u) (terrain v)) ∧ optimum (terrain 99) ∧
    (∃ u ∈ Ioo (99:ℝ) (199/2), finiteAt (terrain u) 400 ∧
      ∀ d, feasible (terrain u) d ↔ 400 < d) ∧
    (400 ∈ floors (terrain (199/2)) ∧ ¬ finiteAt (terrain (199/2)) 400 ∧
      ∀ d, feasible (terrain (199/2)) d ↔ 400 < d) ∧
    (400 ∉ floors (terrain 100) ∧ ∀ d, feasible (terrain 100) d ↔ 400 < d) := by
  refine ⟨motion,fun u => ⟨actual u,(fixed_pass u).1,(fixed_pass u).2,
    crossing_iff u,finite_iff u,time_iff u⟩,records,Thread.straight,?_,?_,?_⟩
  · obtain ⟨u,hu,he⟩ := below_edge
    exact ⟨u,hu,(finite_iff u).mpr hu.2,strictly_more he.ge⟩
  · exact ⟨(crossing_iff _).mpr le_rfl,fun h => lt_irrefl _ ((finite_iff _).mp h),
      optimal_in_case le_rfl⟩
  exact ⟨fun h => (by norm_num : ¬(100:ℝ) ≤ 199/2) ((crossing_iff _).mp h),
    optimal_in_case (by norm_num)⟩

end Water.Thread
