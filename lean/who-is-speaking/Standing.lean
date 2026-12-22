import ChairPrice

/- Two questions pick exactly the same rooms, with disjoint speakers.
   One has a depth-two expression without an ordinary existential.
   The other has no such expression, whatever the remaining budget. -/
namespace Cell
open Plan Preimage TheoremIV
variable {m e h k : Nat} {r u : Table (Sign m)} {s t : Sign m} {q d : Phrase}
variable {a b : Nat}

theorem whereYouStand (em : EM) (n : a < 2^m) (j : 2 ≤ b) (u : b ≤ a+1) :
    let x := requireAll m 0 b a
    let y := census m 0 b (a+1)
    synonymous (.existsNow x) (.existsNow y) ∧
    ¬ general (.both x y) ∧
    (∀ N, atSize N x ↔ atSize N y) ∧
    atSize (a+b+2) x ∧ (∀ N, atSize N x → a+b+2 ≤ N) ∧
    expressible x 0 (a+b) 3 ∧
    (∀ h, ¬expressible x 0 h 2) ∧
    (∀ h, expressible y 0 h 2 ↔ a+1+b ≤ h) := by
  have f := exactRequest em 0 b a n
  rw [amount,Nat.min_eq_right u] at f
  refine ⟨sameRooms em _ _ _ _ _,disjointSpeakers em _ _ _ _ _,sameBounds em _ _ _ _ _,
    (boundedTransfer em _ _).mpr f.1,fun N p => f.2 N ((boundedTransfer em _ _).mp p),?_,?_,?_⟩
  · apply (noBenefit _ _ _ _ _ _).mpr
    exact directBuild em u (Nat.le_add_left _ _) (Nat.le_of_eq (Nat.zero_add _).symm)
      (.inl (Nat.le_refl _))
  · exact fun h z => noTrade em n j u h ((noBenefit _ _ _ _ _ _).mp z)
  · intro h
    rw [exactBearer em n u,Nat.zero_add]
    exact ⟨fun z => z.2.1,fun v => ⟨Nat.le_trans (Nat.le_add_left _ _) v,v,
      by decide,Or.inr (Nat.le_refl _)⟩⟩

theorem sameFive (em : EM) :
    let x := requireAll 1 0 2 1
    let y := census 1 0 2 2
    synonymous (.existsNow x) (.existsNow y) ∧
    ¬ general (.both x y) ∧ atSize 5 x ∧ atSize 5 y ∧
    (∀ N, atSize N y → 5 ≤ N) ∧
    (∀ h, ¬ expressible x 0 h 2) ∧ expressible y 0 4 2 ∧ expressible x 1 2 2 := by
  obtain ⟨w,p,q,t,n,_,v,f⟩ :=
    whereYouStand (m:=1) (a:=1) (b:=2) em (by decide) (by decide) (by decide)
  exact ⟨w,p,t,(q 5).mp t,fun N h => n N ((q N).mpr h),v,(f 4).mpr (by decide),
    (noBenefit _ _ _ _ _ _).mpr (((fiveRewrite em).2.2 1 2).mpr ⟨by decide,by decide⟩)⟩

end Cell

#print axioms Cell.whereYouStand
#print axioms Cell.sameFive
