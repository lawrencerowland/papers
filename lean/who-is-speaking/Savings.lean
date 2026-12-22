import Budgets
import Once

/- The usual repair argument charges every occurrence once. An empty
   existential or a singleton essence argument has no repair to do.
   Keep this observation at the level of occurrences, even under negation. -/
namespace Cell
open Plan Preimage TheoremIV
variable {m e h k : Nat} {r u : Table (Sign m)} {s t : Sign m} {q d : Phrase}
variable {X : Type} {A B : SubsetOf X} {U : Family X} {V : Nat → SubsetOf X}

def idle (A : SubsetOf X) (L : List (Family X)) :=
  ∃ R, R ∈ L ∧ ∀ C, within C A → R C

theorem skipOne (em : EM) (L : List (Family X)) (sub : within B A)
    (ok : ∀ R, R ∈ L → fixable A R) (free : idle A L) :
    ∃ C, between A B C ∧ added (L.length - 1) B C ∧ doneAll L C ∧ 1 ≤ L.length := by
  obtain ⟨R,p,f⟩ := free
  obtain ⟨l,k,rfl⟩ := cutOne L p
  have keep : ∀ T, T ∈ l ++ k → fixable A T := by
    intro T t
    apply ok
    rcases (partOf _ _).mp t with z | z
    · exact (partOf _ _).mpr (.inl z)
    · exact (partOf _ _).mpr (.inr (List.mem_cons_of_mem _ z))
  obtain ⟨C,a,b,c⟩ := postpone em (l ++ k) sub keep
  have len : (l ++ R :: k).length = (l ++ k).length + 1 := by
    rw [List.length_append,List.length_append,List.length_cons,Nat.add_assoc]
  rw [len,Nat.add_sub_cancel]
  refine ⟨C,a,b,?_,Nat.succ_le_succ (Nat.zero_le _)⟩
  intro T t
  rcases (partOf _ _).mp t with z | z
  · exact c T ((partOf _ _).mpr (.inl z))
  · rcases List.mem_cons.mp z with rfl | z
    · exact f C a.2
    · exact c T ((partOf _ _).mpr (.inr z))

theorem actualList (em : EM) (u : Ultra U) (a : U A) {x : X} (e : A x)
    (v : meaning A U V q x) (l : List X) (c : ∀ y, A y → y ∈ l)
    {N : Nat} (b : l.length ≤ N) : short N q := by
  let F : Unit → SubsetOf X := fun _ => A
  let L : Unit → Family X := fun _ => U
  let Z : Nat → Property X Unit := fun n y _ => V n y
  have p : Suitable F L := fun _ => ⟨u,a⟩
  exact ⟨X,Unit,F,_,Z,(),x,l,fun _ => ⟨x,e⟩,makeHere p,e,
    (toLocal em p Z () q x e).mpr v,c,b⟩

theorem cheaper (em : EM) {x g : X} (w : A g) (z : A x)
    (v : meaning A (atPoint g) V q x)
    (a : x = g ∨ idle A (needed A (atPoint g) V q)) : short (cost q + 1) q := by
  have u := principal g
  rcases a with rfl | a
  · let B := fun y => y = x
    have b : atPoint x B := rfl
    have sub : within B A := fun _ y => y.symm ▸ z
    obtain ⟨C,_,⟨l,n,c⟩,b1,d⟩ := thin em u b sub V q
    have t : C x := b1
    refine actualList em u b1 t ((d x t).mp v) (x::l) ?_ (Nat.succ_le_succ n)
    exact fun y h => List.mem_cons.mpr (c y h)
  · let B := fun y => y=x ∨ y=g
    have sub : within B A := fun y t => Or.elim t (fun b => b.symm ▸ z) (fun b => b.symm ▸ w)
    obtain ⟨C,p,⟨l,n,c⟩,d,j⟩ := skipOne em _ sub (permitted em _ _ q) a
    rw [bill] at n j
    have b : atPoint g C := p.1 g (Or.inr rfl)
    have t : C x := p.1 x (Or.inl rfl)
    refine actualList em u b t ((shrink u b p.2 q d x t).mp v) (x::g::l) ?_ ?_
    · intro y h
      rcases c _ h with (f|f)|f
      · exact List.mem_cons.mpr (.inl f)
      · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl f))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ f)
    · have j1 : l.length + 1 ≤ cost q - 1 + 1 := Nat.succ_le_succ n
      rw [Nat.sub_add_cancel j] at j1
      exact Nat.succ_le_succ j1

end Cell

#print axioms Cell.idle
#print axioms Cell.skipOne
#print axioms Cell.actualList
#print axioms Cell.cheaper
