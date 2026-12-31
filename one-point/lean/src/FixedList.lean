import OneRadius
/-! On a fixed compact list, uniform tolerance with even a single friend per tolerance fails to test escorts. All finite lists, including the start, are almost periodic. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open Metric
variable {X : Type} [MetricSpace X] [CompactSpace X] {T : X → X} {x y z : X} {K J U V : Set X}
variable {P : ℕ → Set X} {ε δ : ℝ} {n b t : ℕ}

def oneAtEachScale (T : X → X) (x : X) (K : Set X) :=
  ∀ ε : ℝ, 0 < ε → ∃ y ∈ K, Often fun t => 0 < t ∧ dist (T^[t] x) (T^[t] y) < ε

theorem one_travels (h : oneAtEachScale T x K) : travelsNear T x K := by
  intro ε l
  obtain ⟨z,y,w⟩ := h ε l
  exact w.weaken fun _ v => ⟨v.1,z,y,v.2⟩

theorem fails_radii (c : Continuous T) (f : ∀ y ∈ K, ¬meetAt T x y) :
    ¬ individualRadii T x K := by
  intro a
  obtain ⟨y,b,k⟩ := (assigned_test c).mp a _ (time_in _ 0)
  exact f _ b k

theorem compact_list :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (T : X → X),
      Continuous T ∧ Minimal T ∧ ∃ (x : X) (K : Set X), IsClosed K ∧
        periodicTogether T (insert x K) ∧ (∀ y ∈ K, ¬meetAt T x y) ∧
        oneAtEachScale T x K ∧ ¬ individualRadii T x K ∧ ¬ recursAbove T K := by
  letI : MetrizableSpace RowState := row_meter
  letI : MetricSpace RowState := metrizableSpaceMetric _
  have u : periodicTogether rowStep (insert (spine 0) spineMarks) := by
    rw [common_fixer]
    intro L v
    obtain ⟨p,b,h⟩ := common_fixer.mp together_changes _ v
    exact ⟨p,b,fun a r => h a ((insert_subset_insert on_changes) r)⟩
  have r : oneAtEachScale rowStep (spine 0) spineMarks := by
    intro ε l
    obtain ⟨y,b,h⟩ := one_for_each isOpen_ball (mem_ball_self (x:=spine 0) (half_pos l))
    refine ⟨y,b,h.weaken fun t w => ⟨w.1,?_⟩⟩
    have a := mem_ball.mp w.2.1
    have z := mem_ball.mp w.2.2
    exact lt_of_le_of_lt (dist_triangle_right _ _ (spine 0)) (by linarith)
  have a := fails_radii rowStep_cont apart_spine
  refine ⟨RowState,inferInstance,inferInstance,rowStep,rowStep_cont,row_minimal,
    spine 0,spineMarks,marks_compact.isClosed,u,apart_spine,r,a,fun d => a ?_⟩
  apply (assigned_test rowStep_cont).mpr
  exact carries_escorts rowStep_cont ((moving_test rowStep_cont).mpr
    ⟨marks_compact.isClosed,d,one_travels r⟩)
end
end Lens

#print axioms Lens.one_travels
#print axioms Lens.fails_radii
#print axioms Lens.compact_list
