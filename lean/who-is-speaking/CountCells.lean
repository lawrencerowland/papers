import Small

/- A lower bound uses no cardinal library or choice of an ordering.
   Cut a list in two by the next bit, using just propositional EM. -/
namespace Cell
open Preimage
variable {X : Type} {m : Nat}

theorem divide (em : EM) (f : SubsetOf X) (l : List X) :
    ∃ a b : List X, a.length + b.length = l.length ∧
      (∀ x, x ∈ l → f x → x ∈ a) ∧ (∀ x, x ∈ l → ¬f x → x ∈ b) := by
  induction l with
  | nil => exact ⟨[],[],rfl,fun _ v _ => v,fun _ v _ => v⟩
  | cons x xs ih =>
    obtain ⟨a,b,e,h,k⟩ := ih
    rcases em (f x) with t | t
    · refine ⟨x::a,b,?_,?_,?_⟩
      · rw [List.length_cons,List.length_cons,Nat.succ_add,e]
      · intro y w v
        rcases List.mem_cons.mp w with rfl | w
        · exact List.Mem.head _
        · exact List.mem_cons_of_mem _ (h _ w v)
      · intro y w v
        rcases List.mem_cons.mp w with rfl | w
        · exact (v t).elim
        · exact k _ w v
    · refine ⟨a,x::b,?_,?_,?_⟩
      · rw [List.length_cons,List.length_cons,Nat.add_succ,e]
      · intro y w v
        rcases List.mem_cons.mp w with rfl | w
        · exact (t v).elim
        · exact h _ w v
      · intro y w v
        rcases List.mem_cons.mp w with rfl | w
        · exact List.Mem.head _
        · exact List.mem_cons_of_mem _ (k _ w v)

theorem twoSeats {l : List X} {x y : X} (u : x ∈ l) (v : y ∈ l) (n : x ≠ y) :
    2 ≤ l.length := by
  cases l with
  | nil => cases u
  | cons z l =>
    cases l with
    | nil =>
      have a : x = z := (List.mem_cons.mp u).elim id (fun q => by cases q)
      have b : y = z := (List.mem_cons.mp v).elim id (fun q => by cases q)
      exact (n (a.trans b.symm)).elim
    | cons _ xs => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le xs.length))

def pairs (f : X → Fin m → Prop) (l : List X) :=
  ∀ w : Fin m → Prop, ∃ x y, x ∈ l ∧ y ∈ l ∧ f x = w ∧ f y = w ∧ x ≠ y

theorem doubleCount (em : EM) {f : X → Fin m → Prop} {l : List X}
    (p : pairs f l) : 2^(m+1) ≤ l.length := by
  induction m generalizing l with
  | zero =>
    obtain ⟨_,_,a,b,_,_,n⟩ := p (fun _ => False)
    exact twoSeats a b n
  | succ n ih =>
    obtain ⟨a,b,h,t,r⟩ := divide em (fun x => f x 0) l
    let g := fun x (i : Fin n) => f x i.succ
    have part : ∀ (z : Prop) (k : List X), (∀ x, x ∈ l → (f x 0 ↔ z) → x ∈ k) →
        pairs g k := by
      intro z k keep w
      obtain ⟨x,y,u,v,s,d,ne⟩ := p (Fin.cases (motive:=fun _ => Prop) z w)
      refine ⟨x,y,keep x u ?_,keep y v ?_,?_,?_,ne⟩
      · rw [s]
        exact Iff.rfl
      · rw [d]
        exact Iff.rfl
      · funext i
        exact (congrFun s i.succ).trans (Fin.cases_succ _)
      · funext i
        exact (congrFun d i.succ).trans (Fin.cases_succ _)
    have i := ih (part True a (fun x e z => t x e (z.mpr True.intro)))
    have j := ih (part False b (fun x e z => r x e z.mp))
    rw [Nat.pow_succ,Nat.mul_two,← h]
    exact Nat.add_le_add i j

theorem lower (em : EM) (V : Nat → SubsetOf X) (U : Family X) (A : SubsetOf X)
    (l : List X) (c : ∀ x, A x → x ∈ l)
    (p : ∀ w, (chart m A U V).more ⟨w,False⟩)
    (b : ∃ t, (chart m A U V).present t ∧ t.wins) :
    2^(m+1)+1 ≤ l.length := by
  obtain ⟨a,d,e,h,k⟩ := divide em (fun x => (code m U V x).wins) l
  obtain ⟨_,⟨x,z,rfl⟩,v⟩ := b
  have u := h x (c x z) v
  have i : 1 ≤ a.length := by
    cases a with
    | nil => cases u
    | cons _ xs => exact Nat.succ_le_succ (Nat.zero_le xs.length)
  have j : pairs (fun x => (code m U V x).marks) d := by
    intro w
    obtain ⟨y,r,a1,a2,b1,b2,n⟩ := p w
    refine ⟨y,r,k _ (c _ a1) ?_,k _ (c _ a2) ?_,
      congrArg Sign.marks b1,congrArg Sign.marks b2,n⟩
    · rw [b1]
      exact id
    · rw [b2]
      exact id
  rw [← e,Nat.add_comm]
  exact Nat.add_le_add i (doubleCount em j)

end Cell

#print axioms Cell.divide
#print axioms Cell.twoSeats
#print axioms Cell.pairs
#print axioms Cell.doubleCount
#print axioms Cell.lower
