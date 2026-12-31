import TwoScores
/-! All Borel subsets are represented by scripts whose scores agree on the root. No measurable root answer can be correct for every script applied to itself. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {U V : Set Script} {x c : Script} {u v : Score}

def represents (c : Script) (U : Set Script) :=
  ∀ (x : Script) (u v : Score), scored c x u v → (u [] = true ↔ x ∈ U)

def leaf (U : Set Script) : Script := fun _ n => match n with
  | 0 => true
  | i+1 => decide (door i ⊆ U)

theorem leaf_test (h : IsOpen U) : represents (leaf U) U := by
  intro x u v b
  rw [b.1,verdict,mem_setOf]
  simp only [leaf,decide_eq_true_eq,true_and,Bool.true_eq_false,false_and,or_false]
  exact ⟨by rintro ⟨i,c,e⟩;exact c e,fun g => by
    obtain ⟨i,t,a⟩ := (choose_spec open_index).2 _ h _ g
    exact ⟨i,a,t⟩⟩

def joint (f : ℕ → Script) : Script
  | [] => fun _ => false
  | i::p => f i p

theorem joint_test {D : ℕ → Set Script} {f : ℕ → Script} (a : ∀ i, represents (f i) (D i)) :
    represents (joint f) (⋃ i, D i)ᶜ := by
  intro x u v h
  have b (i : ℕ) : v [i] = true ↔ x ∈ D i :=
    a i x _ _ (child_scored h i)
  rw [h.1,verdict,mem_setOf]
  simp only [joint,List.nil_append,Bool.false_eq_true,false_and,false_or,true_and,selected,
    mem_setOf,b,mem_compl_iff,mem_iUnion,not_exists]

theorem flip_test (e : represents c U) : represents (joint (fun _ => c)) Uᶜ := by
  simpa only [iUnion_const] using (joint_test (f:=fun _ => c) (D:=fun _ => U) (fun _ => e))

theorem all_scripts (h : MeasurableSet U) : ∃ c, represents c U := by
  rw [BorelSpace.measurable_eq (α:=Script)] at h
  change MeasurableSpace.GenerateMeasurable {U : Set Script | IsOpen U} U at h
  induction h with
  | basic U a => exact ⟨_,leaf_test a⟩
  | empty => exact ⟨_,leaf_test isOpen_empty⟩
  | compl _ _ ih =>
    obtain ⟨c,b⟩ := ih
    exact ⟨_,flip_test b⟩
  | iUnion f _ ih =>
    choose g t using ih
    have q := flip_test (joint_test t)
    rw [compl_compl] at q
    exact ⟨_,q⟩

def canScore (x : Script) (b : Bool) := ∃ u v, scored x x u v ∧ u [] = b

theorem covers_every (x : Script) : ∃ b, canScore x b := by
  obtain ⟨u,v,r⟩ := always_scored x x
  exact ⟨_,u,v,r,rfl⟩

theorem diagonal_score (d : MeasurableSet U) (w : ∀ x, canScore x (decide (x ∈ U))) : False := by
  obtain ⟨c,b⟩ := all_scripts d.compl
  obtain ⟨u,v,h,e⟩ := w c
  have q := b c u v h
  rw [e,decide_eq_true_eq,mem_compl_iff] at q
  exact iff_not_self q
end
end Lens

#print axioms Lens.leaf_test
#print axioms Lens.joint_test
#print axioms Lens.flip_test
#print axioms Lens.all_scripts
#print axioms Lens.covers_every
#print axioms Lens.diagonal_score
