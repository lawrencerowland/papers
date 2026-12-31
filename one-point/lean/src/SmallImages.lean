import ProximityLift
import DeleteOne
/-! Choose a minimal compact left ideal in the pointwise enveloping semigroup. Its maps have pairwise distal range. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}
variable [CompactSpace X] [T2Space X]

def leftPiece (T : X → X) (I : Set (X → X)) :=
  I ⊆ envelope T ∧ IsClosed I ∧ I.Nonempty ∧ ∀ p ∈ envelope T, ∀ q ∈ I, p ∘ q ∈ I

theorem smallest_piece (c : Continuous T) :
    ∃ I, leftPiece T I ∧ ∀ J, leftPiece T J → J ⊆ I → J = I := by
  let A := {I | leftPiece T I}
  have v : envelope T ∈ A :=
    ⟨Subset.rfl,envelope_closed _,⟨_,time_in T 0⟩,fun _ b _ d => composed c b d⟩
  have L : ∀ C ⊆ A, IsChain (· ⊆ ·) C → C.Nonempty →
      ∃ I ∈ A, ∀ J ∈ C, I ⊆ J := by
    intro C e l n
    haveI : Nonempty C := nonempty_coe_sort.mpr n
    let F : C → Set (X → X) := fun i => i.val
    have h (i : C) : leftPiece T (F i) := e i.property
    have d : Directed (· ⊇ ·) F := by
      intro i j
      by_cases a : i.val = j.val
      · exact ⟨i,Subset.rfl,a.subset⟩
      rcases l i.property j.property a with b|b
      · exact ⟨i,Subset.rfl,b⟩
      · exact ⟨j,b,Subset.rfl⟩
    have z := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F d
      (fun i => (h i).2.2.1) (fun i => (h i).2.1.isCompact) (fun i => (h i).2.1)
    let i := Classical.arbitrary C
    refine ⟨_,⟨(iInter_subset F i).trans (h i).1,isClosed_iInter (fun j => (h j).2.1),
      z,?_⟩,fun J b => iInter_subset F ⟨J,b⟩⟩
    exact fun p b q r => mem_iInter.mpr fun j =>
      (h j).2.2.2 p b q (mem_iInter.mp r j)
  obtain ⟨I,b,_,u⟩ := zorn_superset_nonempty A L _ v
  exact ⟨I,b,u⟩

theorem left_recover (c : Continuous T) {I : Set (X → X)} (h : leftPiece T I)
    (l : ∀ J, leftPiece T J → J ⊆ I → J = I) (a : p ∈ I) (b : q ∈ I) :
    ∃ r ∈ envelope T, r ∘ p = q := by
  let J := (fun r => r ∘ p) '' envelope T
  have e : J ⊆ I := by
    rintro _ ⟨u,v,rfl⟩
    exact h.2.2.2 _ v _ a
  have w : leftPiece T J := by
    refine ⟨e.trans h.1,((envelope_compact T).image (before_cont p)).isClosed,
      ⟨_,mem_image_of_mem _ (time_in T 0)⟩,?_⟩
    rintro r u _ ⟨s,v,rfl⟩
    exact ⟨_,composed c u v,rfl⟩
  exact (show q ∈ J by rw [l J w e];exact b)

theorem distal_range (c : Continuous T) {I : Set (X → X)} (h : leftPiece T I)
    (l : ∀ J, leftPiece T J → J ⊆ I → J = I) (a : p ∈ I) :
    separateOn T (range p) := by
  rintro q b _ ⟨y,rfl⟩ _ ⟨z,rfl⟩ e
  obtain ⟨r,_,f⟩ := left_recover c h l (h.2.2.2 _ b _ a) a
  exact (congrFun f y).symm.trans ((congrArg r e).trans (congrFun f z))

theorem distal_projection (c : Continuous T) (w : Chorus.carries T x K) :
    ∃ p ∈ envelope T, p ∘ p = p ∧ p ∈ land x K K ∧ separateOn T (range p) := by
  obtain ⟨I,h,l⟩ := smallest_piece c
  obtain ⟨p,a⟩ := h.2.2.1
  obtain ⟨q,b,e,f⟩ := landing_idem c w (h.1 a)
  exact ⟨_,composed c b (h.1 a),f,e,distal_range c h l (h.2.2.2 _ b _ a)⟩
end
end Lens

#print axioms Lens.smallest_piece
#print axioms Lens.left_recover
#print axioms Lens.distal_range
#print axioms Lens.distal_projection
