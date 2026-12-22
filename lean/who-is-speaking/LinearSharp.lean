import Colour

namespace Cell
open Preimage Plan TheoremIV

theorem countColours (em : EM) {X : Type} {m : Nat} (r : Table (Sign m)) (f : X → Sign m)
    (n : Nat) (l : List X)
    (g : ∃ x, x ∈ l ∧ r.winner (f x))
    (missing : ∃ x, x ∈ l ∧ eval r (misses n) (f x))
    (hits : ∀ i, i < n → ∃ x, x ∈ l ∧ eval r (colour i) (f x)) :
    n + 2 ≤ l.length := by
  induction n generalizing l with
  | zero =>
    obtain ⟨x,u,a⟩ := g
    obtain ⟨y,v,b⟩ := missing
    exact twoSeats u v (fun e => ((missesAt r _ 0).mp b).1 (e ▸ a))
  | succ n ih =>
    obtain ⟨a,b,eq,h,k⟩ := divide em (fun x => eval r (colour n) (f x)) l
    obtain ⟨y,v,c⟩ := hits n (Nat.lt_succ_self _)
    have p := h y v c
    have d : 1 ≤ a.length := by
      cases a with
      | nil => cases p
      | cons _ xs => exact Nat.succ_le_succ (Nat.zero_le xs.length)
    have e : n + 2 ≤ b.length := by
      apply ih b
      · obtain ⟨x,u,t⟩ := g
        exact ⟨x,k x u (fun o => ((missesAt r _ n).mp o.1).1 t),t⟩
      · obtain ⟨x,u,t⟩ := missing
        exact ⟨x,k x u (fun o => t.2 o.2),t.1⟩
      · intro i j
        obtain ⟨x,u,t⟩ := hits i (Nat.lt_succ_of_lt j)
        exact ⟨x,k x u (fun o => ((missesAt r _ n).mp o.1).2 i j t.2),t⟩
    rw [← eq,Nat.add_comm a.length]
    have sum := Nat.add_le_add e d
    exact sum

theorem forceLower (em : EM) (n : Nat) (b : Nat → Bool) {N : Nat}
    (h : short N (force b n)) : n+2 ≤ N := by
  obtain ⟨D,I,A,P,V,i,x,L,_,p,a,g,c,v⟩ := h
  let Z := fun k y => V k y i
  let f := code n (record P i) Z
  let r := chart n (A i) (record P i) Z
  have u := acceptsHere p.2.1 i
  have l : Legal r := legalChart em u.1 u.2 n Z
  have w : uses n (force b n) := ⟨seekUses _ _ (Nat.le_refl _),missedUses _ (Nat.le_refl _)⟩
  have t : eval r (force b n) (f x) := (codeTruth em p V _ w i x a).mp g
  obtain ⟨z,d⟩ := (allSeek em l b n _).mp t.1
  apply Nat.le_trans _ v
  apply countColours em r f n L _ ⟨x,c _ a,t.2⟩
  · intro j lt
    obtain ⟨_,⟨y,e,rfl⟩,k⟩ := d j lt
    exact ⟨y,c _ e,k⟩
  · obtain ⟨y,e,k⟩ := l.chosen
    exact ⟨y,c _ e,Eq.mpr (congrArg Sign.wins k) z⟩

theorem linearSharp (em : EM) (n : Nat) (b : Nat → Bool) :
    cost (force b n) = n ∧ short (n+2) (force b n) ∧
      ∀ N, short N (force b n) → n+2 ≤ N := by
  have a := (linear em _).mp ⟨_,forceHolds em b n⟩
  rw [forceCost] at a
  exact ⟨forceCost b n,a,fun _ => forceLower em n b⟩

end Cell

#print axioms Cell.countColours
#print axioms Cell.forceLower
#print axioms Cell.linearSharp
