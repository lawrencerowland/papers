import OpenVisits
import TwoRequirements
import OpenTargets
/-! A decreasing sequence of open sets has a closed limit. There is an intrinsic return condition on this sequence, independent of the start. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {T f g : X → X} {x y : X} {U K J : Set X}
variable {p q : Inside.Beta} {L R : Set Inside.Beta} {d : ℕ}
variable {V W : Set X} {a b : ℕ} {A : Dates}
variable {P : ℕ → Set X}

def coreOf (P : ℕ → Set X) := ⋂ i, closure (P i)

def comesBack (T : X → X) (P : ℕ → Set X) (i : ℕ) : Dates :=
  {t | 0 < t ∧ MapsTo T^[t] (P (t+i)) (P i)}

def recurringChain (T : X → X) (U : Set X) (P : ℕ → Set X) :=
  P 0 = U ∧ Antitone P ∧ (∀ i, IsOpen (P i)) ∧
    ∀ i, Often (fun t => t ∈ comesBack T P i)

theorem around_core (a : Antitone P) (o : IsOpen V) (w : coreOf P ⊆ V) :
    ∃ i, closure (P i) ⊆ V := by
  by_contra! r
  let F := fun i => closure (P i) ∩ Vᶜ
  have b (i : ℕ) : (F i).Nonempty := not_subset.mp (r i)
  have d : Directed (· ⊇ ·) F := by
    intro i j
    exact ⟨max i j,inter_subset_inter (closure_mono (a (le_max_left _ _))) Subset.rfl,
      inter_subset_inter (closure_mono (a (le_max_right _ _))) Subset.rfl⟩
  have f (i : ℕ) : IsClosed (F i) := isClosed_closure.inter o.isClosed_compl
  obtain ⟨y,l⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F d b
    (fun i => (f i).isCompact) f
  exact (mem_iInter.mp l 0).2 (w (mem_iInter.mpr fun i => (mem_iInter.mp l i).1))

theorem nested_core (c : Continuous T) (a : Antitone P)
    (h : ∀ i, Often (fun t => t ∈ Chorus.route T x P i)) :
    Chorus.carries T x (coreOf P) := by
  have g (V) (o : IsOpen V) (w : coreOf P ⊆ V) :
      Often (fun t => t ∈ Chorus.move T x (coreOf P) V) := by
    obtain ⟨i,b⟩ := around_core a o w
    apply (h i).weaken
    rintro t ⟨z,l,d⟩
    exact ⟨z,b (subset_closure l),fun _ r =>
      b (d.closure (c.iterate t) (mem_iInter.mp r _))⟩
  refine ⟨isClosed_iInter fun _ => isClosed_closure,?_,g⟩
  by_contra z
  obtain ⟨_,_,_,l,_⟩ := (g ∅ isOpen_empty fun y l => (z ⟨y,l⟩).elim).late 0
  exact l

theorem chain_from_diary (c : Continuous T) (o : IsOpen U) (h : Diary T x U ∈ central) :
    ∃ P, recurringChain T U P ∧ escorts T x (coreOf P) := by
  obtain ⟨P,e,a,u,r⟩ := Chorus.open_necessary c o h
  exact ⟨P,⟨e,a,u,fun i => (r i).weaken fun _ w => ⟨w.1,w.2.2⟩⟩,
    carries_escorts c (nested_core c a r)⟩
end
end Lens

#print axioms Lens.around_core
#print axioms Lens.nested_core
#print axioms Lens.chain_from_diary
