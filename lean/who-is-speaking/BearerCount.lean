import BearerCalls

namespace Cell
open Plan Preimage TheoremIV
variable {m e h k : Nat} {r u : Table (Sign m)} {s t : Sign m} {q d : Phrase}

theorem censusPossible (em : EM) (m p r a : Nat) :
    ∃ N, short N (census m p r a) := by
  have j := legalPacked m
  apply (smallTest em (censusPrice m p r a).1).mpr
  exact ⟨packed m,_,j,True.intro,j.chosen,(censusReads em j True.intro p r a j.chosen).mpr
     ⟨rfl,fun _ _ => ⟨.inr id,fun _ => id⟩⟩⟩

theorem censusMinimum (em : EM) (p r a : Nat) (n : a ≤ 2^m) {N : Nat}
    (z : short N (census m p r a)) : a + min a r + 1 ≤ N := by
  obtain ⟨D,I,A,P,V,i,x,l,_,h,e,f,c,g⟩ := z
  apply Nat.le_trans _ g
  cases a with
  | zero =>
    rw [Nat.min_eq_left (Nat.zero_le r)]
    have w := c x e
    cases l with
    | nil => cases w
    | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  | succ a =>
    let Z := fun k y => V k y i
    let t := code m (record P i) Z
    let R := chart m (A i) (record P i) Z
    have u := acceptsHere h.2.1 i
    have b : Legal R := legalChart em u.1 u.2 m Z
    have win : R.chosen.wins := finitePicked em u.1 l (u.1.up u.2 c) m Z
    have v : eval R (census m p r (a+1)) (t x) :=
      (codeTruth em h V _ (censusPrice m p r (a+1)).1 i x e).mp f
    have w : R.present (t x) := ⟨x,e,rfl⟩
    have o := ((censusReads em b win p r (a+1) w).mp v).2
    obtain ⟨s,d,k⟩ := b.chosen
    have point : (t s).wins := Eq.mpr (congrArg Sign.wins k) win
    rw [Nat.add_right_comm a 1]
    apply separateCount em (x:=t) r a n ⟨s,c _ d,point⟩
    intro j y
    obtain ⟨⟨x0,p0,v0⟩,j0⟩ := o j (Nat.lt_succ_of_le y)
    refine ⟨⟨x0,c x0 p0,v0⟩,?_⟩
    intro small
    obtain ⟨x1,x2,p1,p2,v1,v2,ne⟩ := j0 small
    exact ⟨x1,x2,c x1 p1,c x2 p2,v1,v2,ne⟩

theorem censusLower (em : EM) {a r : Nat} (n : a ≤ 2^m) (b : r ≤ a)
    (f : a-e+r ≤ h) (w : 2 ≤ k ∨ (1 ≤ k ∧ r=0)) :
    attains m e h k (a+r+1) := by
  have z := censusPrice m e r a
  have g := @censusMinimum m em e r a n
  refine ⟨census m e r a,⟨⟨z.1,?_,?_⟩,?_⟩,censusPossible em m e r a,?_⟩
  · rw [censusEx]; exact Nat.min_le_right _ _
  · rw [z.2.2.1,Nat.min_eq_right b]; exact f
  · rcases w with j|⟨j,u⟩
    · exact Nat.le_trans z.2.2.2.1 j
    · exact Nat.le_trans (z.2.2.2.2 u) j
  · intro N y
    have j := g y
    rw [Nat.min_eq_right b] at j
    exact j

theorem singleCalls (em : EM) (m e h : Nat) :
    attains m e h 1 (min (e+h) (2^m)+1) := by
  apply censusLower em (Nat.min_le_right _ _) (Nat.zero_le _)
    _ (.inr ⟨Nat.le_refl _,rfl⟩)
  rw [Nat.add_zero,Nat.sub_le_iff_le_add,Nat.add_comm h e]
  exact Nat.min_le_left _ _

theorem doubleCalls (em : EM) (m e h : Nat) (x : 2^m < h) :
    attains m e h 2 (min (e+h) (2^m+2^m)+1) := by
  let n := 2^m
  let c := min (e+h) (n+n)
  have u : n ≤ c := Nat.le_min.mpr
    ⟨Nat.le_trans (Nat.le_of_lt x) (Nat.le_add_left _ _),Nat.le_add_right _ _⟩
  have w : c-n ≤ n := Nat.sub_le_iff_le_add.mpr (Nat.min_le_right _ _)
  have b : n + (c-n) = c := Nat.add_sub_of_le u
  have f : n-e+(c-n) ≤ h := by
    rcases Nat.le_total n e with z|z
    · rw [Nat.sub_eq_zero_of_le z,Nat.zero_add]
      exact Nat.le_trans w (Nat.le_of_lt x)
    · rw [Nat.add_comm,← Nat.add_sub_assoc z,Nat.add_comm (c-n),b,
        Nat.sub_le_iff_le_add,Nat.add_comm h e]
      exact Nat.min_le_left _ _
  have t := censusLower (m:=m) (k:=2) em (Nat.le_refl _) w f (.inl (Nat.le_refl _))
  rw [b] at t
  exact t

end Cell

#print axioms Cell.censusPossible
#print axioms Cell.censusMinimum
#print axioms Cell.censusLower
#print axioms Cell.singleCalls
#print axioms Cell.doubleCalls
