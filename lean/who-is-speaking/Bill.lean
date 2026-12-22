import Fees

namespace Cell
open Plan Preimage TheoremIV
variable {X : Type} {m : Nat}

def amount (a r : Nat) := a + min (a+1) r + 2

def owes (x : X → Sign m) (l : List X) (r i : Nat) :=
    (∃ y, y ∈ l ∧ x y = shade m i) ∧
    (i < r → ∃ y z, y ∈ l ∧ z ∈ l ∧ x y = shade m i ∧ x z = shade m i ∧ y ≠ z)

theorem restrictOwes {x : X → Sign m} {l : List X} {r i : Nat}
    (p : owes x l r i) {b : List X}
    (h : ∀ t, t ∈ l → x t = shade m i → t ∈ b) : owes x b r i := by
  obtain ⟨⟨y,f,g⟩,v⟩ := p
  refine ⟨⟨y,h _ f g,g⟩,?_⟩
  intro e
  obtain ⟨s,t,u,w,j,k,n⟩ := v e
  exact ⟨s,t,h _ u j,h _ w k,j,k,n⟩

theorem charge {x : X → Sign m} {l : List X} {r i : Nat} (p : owes x l r i) :
    1 + extraCost r i ≤ l.length := by
  rcases Nat.lt_or_ge i r with h|h
  · obtain ⟨_,_,a,b,_,_,n⟩ := p.2 h
    rw [extraCost,if_pos h]
    exact twoSeats a b n
  · obtain ⟨y,u,_⟩ := p.1
    rw [extraCost,if_neg (Nat.not_lt_of_ge h)]
    cases l with
    | nil => cases u
    | cons _ xs => exact Nat.succ_le_succ (Nat.zero_le _)

theorem separateCount (em : EM) {x : X → Sign m} {l : List X} (r a : Nat)
    (n : a < 2^m) (z : ∃ y, y ∈ l ∧ (x y).wins) (v : ∀ i, i ≤ a → owes x l r i) :
    amount a r ≤ l.length := by
  induction a generalizing l with
  | zero =>
    obtain ⟨A,B,e,h,k⟩ := divide em (fun y => x y = shade m 0) l
    have t := charge (restrictOwes (v 0 (Nat.le_refl _)) h)
    obtain ⟨y,p,w⟩ := z
    have g := k y p (fun b => (Eq.mp (congrArg Sign.wins b) w : False))
    have d : 1 ≤ B.length := by
      cases B with
      | nil => cases g
      | cons _ xs => exact Nat.succ_le_succ (Nat.zero_le _)
    have q := Nat.add_le_add t d
    rw [e,Nat.add_comm 1] at q
    rw [amount,increment r 0,Nat.min_eq_left (Nat.zero_le r),
      Nat.zero_add (extraCost r 0),Nat.zero_add (extraCost r 0)]
    exact q
  | succ a ih =>
    obtain ⟨A,B,e,h,k⟩ := divide em (fun y => x y = shade m (a+1)) l
    have t := charge (restrictOwes (v (a+1) (Nat.le_refl _)) h)
    obtain ⟨y,p,w⟩ := z
    have g := k y p (fun b => (Eq.mp (congrArg Sign.wins b) w : False))
    have f : ∀ i, i ≤ a → owes x B r i := by
      intro i b
      apply restrictOwes (v i (Nat.le_succ_of_le b))
      intro s c u
      have j : i < a+1 := Nat.lt_succ_of_le b
      exact k s c (fun v1 => Nat.ne_of_lt j
          (separate (Nat.lt_trans j n) n (u.symm.trans v1)))
    have d := ih (Nat.lt_of_succ_lt n) ⟨y,g,w⟩ f
    have q := Nat.add_le_add t d
    rw [e] at q
    rw [amount,increment r (a+1)]
    apply Nat.le_trans _ q
    unfold amount
    rw [Nat.add_comm a 1,Nat.add_comm (min _ _) (extraCost _ _),Nat.add_assoc 1 a,
      Nat.add_left_comm a (extraCost _ _),← Nat.add_assoc 1,Nat.add_assoc (1+extraCost _ _)]
    exact Nat.le_refl _

theorem amountNeeded (em : EM) (p r a : Nat) (n : a < 2^m) {N : Nat}
    (z : short N (requireAll m p r a)) : amount a r ≤ N := by
  obtain ⟨D,I,A,P,V,i,x,l,_,h,e,f,c,g⟩ := z
  let Z := fun k y => V k y i
  let t := code m (record P i) Z
  let R := chart m (A i) (record P i) Z
  have u := acceptsHere h.2.1 i
  have b : Legal R := legalChart em u.1 u.2 m Z
  have v : eval R (requireAll m p r a) (t x) :=
      (codeTruth em h V _ (accounts m p r a).1 i x e).mp f
  have w : R.present (t x) := ⟨x,e,rfl⟩
  obtain ⟨win,_,o⟩ := (listMeaning em b p r a _ w).mp v
  obtain ⟨s,d,k⟩ := b.chosen
  have point : (t s).wins := Eq.mpr (congrArg Sign.wins k) win
  apply Nat.le_trans _ g
  apply separateCount em (x:=t) r a n ⟨s,c _ d,point⟩
  intro j y
  obtain ⟨⟨x0,p0,v0⟩,j0⟩ := o j y
  refine ⟨⟨x0,c x0 p0,v0⟩,?_⟩
  intro small
  obtain ⟨x1,x2,p1,p2,v1,v2,ne⟩ := j0 small
  exact ⟨x1,x2,c x1 p1,c x2 p2,v1,v2,ne⟩

theorem exactRequest (em : EM) (p r a : Nat) (n : a < 2^m) :
    short (amount a r) (requireAll m p r a) ∧
    ∀ N, short N (requireAll m p r a) → amount a r ≤ N := by
  have f := (linear em _).mp ⟨_,constructed em m p r a⟩
  rw [(accounts m p r a).2.1] at f
  exact ⟨f,fun _ => amountNeeded em p r a n⟩

end Cell

#print axioms Cell.amount
#print axioms Cell.owes
#print axioms Cell.restrictOwes
#print axioms Cell.charge
#print axioms Cell.separateCount
#print axioms Cell.amountNeeded
#print axioms Cell.exactRequest
