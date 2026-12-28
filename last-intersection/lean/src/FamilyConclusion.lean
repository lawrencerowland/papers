import Interior
open Set Function
namespace Feedback
variable {G : Type*} [AddSemigroup G]
variable {L H K : Set (Set G)} {A B R E D U V : Set G}

/- The missing unshifted factor is introduced last, using
   only the base-family conclusion of lower. -/
theorem maintain (c : Conditions L)
    (d : test (preserves (generated L)) A ∈ preserves (generated L))
    (p : rich L R) (s : R ⊆ test (preserves (generated L)) A) :
    rich L (A ∩ R) := by
  intro E g e
  have y : interior R E ∈ generated L :=
    ⟨_,Subset.rfl,interior_rich c p g (fun _ t => (e t).2)⟩
  have q := attach (A:=A) y g (fun _ t => s (e t).2)
  refine c.ascent (lower c d q) ?_
  rintro t ⟨a,⟨b,h⟩,f⟩
  exact ⟨⟨a,b⟩,fun i v => ⟨f i v,h i v⟩⟩

theorem inclusion (c : Conditions L) :
    plus (preserves (generated L)) (preserves (generated L)) ⊆ preserves (generated L) := by
  intro A d B p
  obtain ⟨R,s,g⟩ := d B p
  have a := maintain c (A:=A) d g (fun _ t => (s t).1)
  exact ⟨A ∩ R,fun _ t => ⟨t.1,(s t.2).2⟩,a⟩

theorem abstract_idempotence (c : Conditions L) :
    crossed (generated L) ⊆ plus (crossed (generated L)) (crossed (generated L)) := by
  apply transfer (up_crossed (generated_up L))
  rw [dual_crossed (generated_up L)]
  exact inclusion c

end Feedback

#print axioms Feedback.maintain
#print axioms Feedback.inclusion
#print axioms Feedback.abstract_idempotence
