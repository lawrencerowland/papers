import Small

/- A request can be inactive now and become active later.
   Each failed request is made permanently true by a single addition.
   No ordering of the population or choice of simultaneous repairs. -/
namespace Cell
open Preimage
variable {X : Type} {A B C : SubsetOf X} {R : Family X}

def within (A B : SubsetOf X) := ∀ x, A x → B x
def join (B : SubsetOf X) (x : X) := fun y => B y ∨ y = x
def fixable (A : SubsetOf X) (R : Family X) :=
  ∀ B, within B A → ¬R B → ∃ x, A x ∧ ∀ C, within B C → C x → R C
def between (A B C : SubsetOf X) := within B C ∧ within C A
def added (n : Nat) (B C : SubsetOf X) :=
  ∃ l : List X, l.length ≤ n ∧ ∀ y, C y → B y ∨ y ∈ l
def doneAll (L : List (Family X)) (C : SubsetOf X) := ∀ q, q ∈ L → q C

theorem cutOne {T : Type} {t : T} (l : List T) (h : t ∈ l) :
    ∃ a b, l = a ++ t::b := by
  induction l with
  | nil => cases h
  | cons y ys k =>
    rcases List.mem_cons.mp h with rfl | p
    · exact ⟨[],ys,rfl⟩
    · obtain ⟨a,b,rfl⟩ := k p
      exact ⟨y::a,b,rfl⟩

theorem postpone (em : EM) (L : List (Family X)) (sub : within B A)
    (ok : ∀ R, R ∈ L → fixable A R) :
    ∃ C, between A B C ∧ added L.length B C ∧ doneAll L C := by
  suffices ∀ n, L.length ≤ n →
      ∃ C, between A B C ∧ added L.length B C ∧ doneAll L C from this _ (Nat.le_refl _)
  intro n
  induction n generalizing B L with
  | zero =>
    intro b
    have t : L = [] := by
      cases L with
      | nil => rfl
      | cons _ xs => exact (Nat.not_succ_le_zero xs.length b).elim
    subst L
    refine ⟨B,⟨fun _ => id,sub⟩,⟨[],Nat.le_refl _,fun _ z => .inl z⟩,?_⟩
    intro _ h
    cases h
  | succ n ih =>
    intro b
    rcases em (doneAll L B) with h | h
    · exact ⟨B,⟨fun _ => id,sub⟩,⟨[],Nat.zero_le _,fun _ z => .inl z⟩,h⟩
    obtain ⟨q,f⟩ := em.missing h
    obtain ⟨m,fail⟩ := em.fails f
    obtain ⟨x,a,r⟩ := ok q m B sub fail
    obtain ⟨l,k,rfl⟩ := cutOne L m
    have eq : (l ++ q::k).length = (l++k).length+1 := by
      rw [List.length_append,List.length_append,List.length_cons,Nat.add_assoc]
    rw [eq] at b
    have next : within (join B x) A := by
      rintro y (u | e)
      · exact sub _ u
      · exact e.symm ▸ a
    have still : ∀ t, t ∈ l++k → fixable A t := by
      intro t u
      apply ok
      rcases (partOf _ _).mp u with z | z
      · exact (partOf _ _).mpr (.inl z)
      · exact (partOf _ _).mpr (.inr (List.mem_cons_of_mem _ z))
    obtain ⟨C,⟨inc,z⟩,⟨s,u,v⟩,g⟩ := ih (l++k) next still (Nat.le_of_succ_le_succ b)
    have old : within B C := fun _ h => inc _ (.inl h)
    refine ⟨C,⟨old,z⟩,⟨x::s,?_,?_⟩,?_⟩
    · rw [List.length_cons,eq]
      exact Nat.succ_le_succ u
    · intro y e
      rcases v y e with (j | j) | j
      · exact .inl j
      · exact .inr (List.mem_cons.mpr (.inl j))
      · exact .inr (List.mem_cons_of_mem _ j)
    · intro t e
      rcases (partOf _ _).mp e with o | o
      · exact g _ ((partOf _ _).mpr (.inl o))
      · rcases List.mem_cons.mp o with rfl | j
        · exact r C old (inc x (.inr rfl))
        · exact g _ ((partOf _ _).mpr (.inr j))

end Cell

#print axioms Cell.within
#print axioms Cell.join
#print axioms Cell.fixable
#print axioms Cell.between
#print axioms Cell.added
#print axioms Cell.doneAll
#print axioms Cell.cutOne
#print axioms Cell.postpone
