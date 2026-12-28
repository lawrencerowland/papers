import Mathlib.Data.Set.Finite
import Mathlib.Algebra.Group.Defs
open Set Function
namespace Feedback
variable {G : Type*} [AddSemigroup G]
variable {L H K : Set (Set G)} {A B R E D U V : Set G}

/- Left shifts, in additive notation. No commutativity needed.
   A family is upward closed when explicitly stipulated. -/

def lag (A : Set G) (n : G) := {t | n+t ∈ A}

def test (H : Set (Set G)) (A : Set G) := {n | lag A n ∈ H}

def plus (H K : Set (Set G)) := {A | test K A ∈ H}

def up (H : Set (Set G)) := ∀ ⦃B A : Set G⦄, B ∈ H → B ⊆ A → A ∈ H

def dual (H : Set (Set G)) := {A | ∀ B ∈ H, (A ∩ B).Nonempty}

def crossed (H : Set (Set G)) :=
  {A | ∃ B ∈ H, ∃ D ∈ dual H, A = B ∩ D}

def preserves (H : Set (Set G)) := {A | ∀ B ∈ H, A ∩ B ∈ H}

theorem up_dual (H : Set (Set G)) : up (dual H) := by
  intro A B h a C c
  obtain ⟨x,u,v⟩ := h _ c
  exact ⟨x,a u,v⟩

theorem up_plus (h : up H) (k : up K) : up (plus H K) := by
  intro A B g a
  exact h (show test K A ∈ H from g) (fun _ p => k p (fun _ u => a u))

theorem up_crossed (h : up H) : up (crossed H) := by
  rintro _ A ⟨B,b,D,d,rfl⟩ a
  exact ⟨A ∪ B,h b (subset_union_right ..),A ∪ D,up_dual _ d (subset_union_right ..),
    Set.Subset.antisymm (fun _ z => ⟨Or.inl z,Or.inl z⟩)
      (fun _ z => z.1.elim id fun p => z.2.elim id fun q => a ⟨p,q⟩)⟩

theorem dual_iff (h : up H) : A ∈ dual H ↔ Aᶜ ∉ H := by
  constructor
  · intro f e
    obtain ⟨_,v,w⟩ := f _ e
    exact w v
  intro a B b
  by_contra c
  exact a (h b (fun x v u => c ⟨x,u,v⟩))

theorem dual_crossed (h : up H) : dual (crossed H) = preserves H := by
  ext A
  constructor
  · intro g B b
    by_contra c
    have y : (A ∩ B)ᶜ ∈ dual H := (dual_iff h).mpr (by rwa [compl_compl])
    obtain ⟨t,u,v,w⟩ := g _ ⟨B,b,_,y,rfl⟩
    exact w ⟨u,v⟩
  rintro g _ ⟨B,b,D,d,rfl⟩
  obtain ⟨t,u,v,w⟩ := d _ (g B b)
  exact ⟨t,v,w,u⟩

theorem dual_plus (h : up H) (k : up K) :
    dual (plus H K) = plus (dual H) (dual K) := by
  ext A
  have d : (test (dual K) A)ᶜ = test K Aᶜ := by
    ext n
    change (lag A n ∉ dual K) ↔ lag Aᶜ n ∈ K
    rw [dual_iff k,not_not]
    rfl
  change A ∈ dual (plus H K) ↔ test (dual K) A ∈ dual H
  rw [dual_iff (up_plus h k),dual_iff h,d]
  rfl

theorem transfer (h : up H) (a : plus (dual H) (dual H) ⊆ dual H) : H ⊆ plus H H := by
  intro A b
  by_contra c
  have y : Aᶜ ∈ dual (plus H H) := (dual_iff (up_plus h h)).mpr (by rwa [compl_compl])
  rw [dual_plus h h] at y
  exact (dual_iff h).mp (a y) (by rwa [compl_compl])

end Feedback

#print axioms Feedback.up_dual
#print axioms Feedback.up_plus
#print axioms Feedback.up_crossed
#print axioms Feedback.dual_iff
#print axioms Feedback.dual_crossed
#print axioms Feedback.dual_plus
#print axioms Feedback.transfer
