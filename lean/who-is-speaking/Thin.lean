import Requests

namespace Cell
open Plan Preimage TheoremIV
variable {X : Type} {A B : SubsetOf X} {U : Family X} {V : Nat → SubsetOf X}

theorem votesSame {p q : SubsetOf X} (u : Ultra U) (a : U A)
    (h : ∀ x, A x → (p x ↔ q x)) : U p ↔ U q :=
  ⟨fun t => u.up (u.meet a t) (fun x v => (h x v.1).mp v.2),
   fun t => u.up (u.meet a t) (fun x v => (h x v.1).mpr v.2)⟩

theorem shrink (u : Ultra U) (b : U B) (sub : within B A) (q : Phrase)
    (z : doneAll (needed A U V q) B) :
    ∀ x, B x → (meaning A U V q x ↔ meaning B U V q x) := by
  induction q with
  | atom _ | yes | necessary | bearer => exact fun _ _ => Iff.rfl
  | can _ ih => exact ih z
  | oppositeOf _ ih => exact fun x a => not_congr (ih z x a)
  | both _ _ h k =>
    exact fun x a => and_congr (h (fun _ t => z _ ((partOf _ _).mpr (.inl t))) x a)
      (k (fun _ t => z _ ((partOf _ _).mpr (.inr t))) x a)
  | positive d ih => exact fun _ _ => votesSame u b (ih z)
  | existsNow d ih =>
    have keep : keepOne A (meaning A U V d) B := z _ (List.Mem.head _)
    have h := ih (fun _ j => z _ (List.mem_cons_of_mem _ j))
    intro _ _
    constructor
    · intro a
      obtain ⟨y,w,v⟩ := keep a
      exact ⟨y,w,(h y w).mp v⟩
    · rintro ⟨y,w,v⟩
      exact ⟨y,sub y w,(h y w).mpr v⟩
  | essence d ih =>
    have keep : keepOther A (meaning A U V d) B := z _ (List.Mem.head _)
    have h := ih (fun _ j => z _ (List.mem_cons_of_mem _ j))
    intro x a
    constructor
    · rintro ⟨e,f⟩
      exact ⟨(h x a).mp e,fun y w v => f _ (sub y w) ((h y w).mpr v)⟩
    · rintro ⟨e,f⟩
      have t := (h x a).mpr e
      exact ⟨t,keep x a t (fun y w v => f y w ((h y w).mp v))⟩

theorem thin (em : EM) (u : Ultra U) (b : U B) (s : within B A)
    (V : Nat → SubsetOf X) (q : Phrase) :
    ∃ C, between A B C ∧ added (cost q) B C ∧ U C ∧
         ∀ x, C x → (meaning A U V q x ↔ meaning C U V q x) := by
  obtain ⟨C,d,h,z⟩ := postpone em _ s (permitted em U V q)
  rw [bill] at h
  have c := u.up b d.1
  exact ⟨C,d,h,c,shrink u c d.2 q z⟩

theorem toLocal {I : Type} {F : I → SubsetOf X} {L : I → Family X}
    (em : EM) (l : Suitable F L) (Z : Nat → Property X I) (i : I) (d : Phrase) :
    ∀ x, F i x → (interpret (here F (askHere L)) Z d x i ↔
    meaning (F i) (L i) (fun n y => Z n y i) d x) := by
  induction d with
  | yes | atom _ => exact fun _ _ => Iff.rfl
  | oppositeOf _ h => exact fun x a => not_congr (h x a)
  | both _ _ h k => exact fun x a => and_congr (h x a) (k x a)
  | can _ ih =>
    intro x a
    constructor
    · rintro ⟨j,e,t⟩
      change i=j at e
      subst j
      exact (ih x a).mp t
    · exact fun t => ⟨i,rfl,(ih x a).mpr t⟩
  | existsNow _ h =>
    intro _ _
    exact ⟨fun ⟨x,a,u⟩ => ⟨x,a,(h x a).mp u⟩,fun ⟨x,a,u⟩ => ⟨x,a,(h x a).mpr u⟩⟩
  | positive _ h => exact fun _ _ => votesSame (l i).1 (l i).2 h
  | essence _ h =>
    intro x a
    refine hereEss.trans ?_
    exact ⟨fun ⟨e,f⟩ => ⟨(h x a).mp e,fun y w g => f y w ((h y w).mpr g)⟩,
       fun ⟨e,f⟩ => ⟨(h x a).mpr e,fun y w g => f y w ((h y w).mp g)⟩⟩
  | bearer => exact fun x _ => hereBearer em l i x
  | necessary =>
    intro x a
    refine ⟨fun _ => True.intro,?_⟩
    intro _ _ t j e
    change i=j at e
    subst j
    exact ⟨x,a,t.1⟩

end Cell

#print axioms Cell.votesSame
#print axioms Cell.shrink
#print axioms Cell.thin
#print axioms Cell.toLocal
