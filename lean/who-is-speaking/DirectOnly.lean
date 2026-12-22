import BlindSpot

/- Even when no pair is demanded, test the proposed translation
   at a repeated starting type. Make the repetition explicit at
   depth one, without spending an existential occurrence. -/
namespace Cell
open Plan Preimage TheoremIV
variable {m e h k : Nat} {r u : Table (Sign m)} {s t : Sign m} {q d : Phrase}
variable {a b N : Nat}

theorem extraStart (em : EM) (z : short N (.both (requireAll m 0 b a) (need m 1 0))) :
    short N (requireAll m 0 1 a) := by
  obtain ⟨D,I,A,P,V,i,x,l,w,h,e,f,c,g⟩ := z
  refine ⟨D,I,A,P,V,i,x,l,w,h,e,?_,c,g⟩
  let Z := fun k y => V k y i
  let t := code m (record P i) Z
  let R := chart m (A i) (record P i) Z
  have u := acceptsHere h.2.1 i
  have y : Legal R := legalChart em u.1 u.2 m Z
  have p : R.present (t x) := ⟨x,e,rfl⟩
  have v := (codeTruth em h V _ (accounts m 0 b a).1 i x e).mp f.1
  have d := (codeTruth em h V _ (needPrice m 1 0).1 i x e).mp f.2
  obtain ⟨win,t0,o⟩ := (listMeaning em y 0 b a _ p).mp v
  have j : R.more (shade m 0) :=
    t0 ▸ ((which em y 1 0 _ p).mp d).2 (Nat.zero_lt_succ _)
  apply (codeTruth em h V _ (accounts m 0 1 a).1 i x e).mpr
  apply (listMeaning em y 0 1 a _ p).mpr
  refine ⟨win,t0,fun k b => ⟨(o k b).1,?_⟩⟩
  intro t
  have i0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ t)
  subst k
  exact j

theorem oneNeeds (em : EM) (n : a < 2^m) (x : rendition m a b e h 1) : a ≤ e := by
  obtain ⟨p,c,w⟩ := x
  let d := need m 1 0
  let r := packed m
  let s := shade m 0
  have l := legalPacked m
  have y : r.present s := .inr id
  have z : eval r p s :=
    (agreeAt em l True.intro y c.1.1 (accounts m 0 b a).1 w).mpr (packedTruth em m a b)
  have v : eval r d s := (which em l 1 0 _ y).mpr ⟨rfl,fun _ => id⟩
  have j : withinDepth m 1 d :=
    ⟨(needPrice m 1 0).1,Nat.le_trans (Nat.le_of_eq (needDepth m 1 0)) (oneStep 1 0)⟩
  have p0 : exCost d = 0 := by
    obtain ⟨_,g,k⟩ := needPrice m 1 0
    rw [sumCost,k] at g
    exact Nat.add_right_cancel (g.trans (Nat.zero_add _).symm)
  have o : exCost (.both p d) ≤ e := by rw [exCost,p0]; exact c.1.2.1
  have f : s ≠ r.chosen := fun h => (Eq.mpr (congrArg Sign.wins h) True.intro : False)
  have t := repeatStart em l True.intro y (paired ⟨c.1.1,c.2⟩ j)
    ⟨z,v⟩ f (.inl id) o
  have u : synonymous (.both p d) (.both (requireAll m 0 b a) d) :=
    fun M h V i x g => and_congr (w M h V i x g) Iff.rfl
  have K := extraStart em ((sameSizes u).mp (relax t (Nat.min_le_left _ _)))
  have L := amountNeeded em _ _ _ n K
  rw [amount,Nat.min_eq_right (Nat.succ_le_succ (Nat.zero_le a))] at L
  exact Nat.le_of_add_le_add_right (show a+3 ≤ e+3 from L)

theorem needsLayer (em : EM) (n : a < 2^m) (j : 1 ≤ a) (u : b ≤ a+1)
    (x : rendition m a b e h k) : 1 ≤ k := by
  cases k with
  | zero =>
    have t : a+b+2 ≤ 0+2 := requiredRoom em n u x
    have f := Nat.le_trans j (Nat.le_trans (Nat.le_add_right a b) (Nat.le_of_add_le_add_right t))
    exact (Nat.not_succ_le_zero _ f).elim
  | succ k => exact Nat.succ_le_succ (Nat.zero_le _)

end Cell

#print axioms Cell.extraStart
#print axioms Cell.oneNeeds
#print axioms Cell.needsLayer
