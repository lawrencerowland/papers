import AtBearer

namespace Cell
open Plan Preimage TheoremIV
variable {m e h k : Nat} {r u : Table (Sign m)} {s t : Sign m} {q d : Phrase}
variable {a b : Nat}

theorem atPacked (em : EM) (v : uses m d)
    (w : synonymous d (census m 0 b a)) : eval (packed m) d (packed m).chosen := by
  have l := legalPacked m
  exact (agreeAt em l True.intro l.chosen v (censusPrice m 0 b a).1 w).mpr
    ((censusReads em l True.intro 0 b a l.chosen).mpr
      ⟨rfl,fun _ _ => ⟨.inr id,fun _ => id⟩⟩)

theorem bearerCost (em : EM) (n : a ≤ 2^m) (u : b ≤ a) (v : limits m e h d)
    (w : synonymous d (census m 0 b a)) : a+b ≤ e+h := by
  have l := legalPacked m
  have p := atPacked em v.1 w
  have t : short (cost d + 1) d :=
    Or.elim (savingOrActive em l True.intro l.chosen v.1 p) id (fun j => (j.1 rfl).elim)
  have x := censusMinimum em 0 b a n ((sameSizes w).mp t)
  rw [Nat.min_eq_right u] at x
  exact Nat.le_trans (Nat.le_of_succ_le_succ x) (paid v)

theorem bearerNesting (em : EM) (x : withinDepth m k d)
    (w : synonymous d (census m 0 b (a+1))) : 1 ≤ k ∧ (b = 0 ∨ 2 ≤ k) := by
  let r := packed m
  have l := legalPacked m
  have p := atPacked em x.1 w
  have a1 := (censusPrice m 0 b (a+1)).1
  have first : 1 ≤ k := by
    rcases k with _|k
    · let u := room r (fun t => t = r.chosen) (fun _ => False)
      have j : Legal u := roomOK l True.intro rfl
      have y := (flatMatch l j r.chosen d x).mp p
      have z := (agreeAt em j True.intro j.chosen x.1 a1 w).mp y
      have T := ((censusReads em j True.intro 0 b (a+1) j.chosen).mp z).2
      have h := (T 0 (Nat.zero_lt_succ _)).1.2
      exact (Eq.mpr (congrArg Sign.wins h) True.intro : False).elim
    · exact Nat.succ_le_succ (Nat.zero_le _)
  refine ⟨first,?_⟩
  rcases Nat.eq_or_lt_of_le first with t|t
  · subst k
    rcases Nat.eq_or_lt_of_le (Nat.zero_le b) with z|z
    · exact .inl z.symm
    let u := room r (fun _ => True) (fun _ => False)
    have j : Legal u := roomOK l True.intro True.intro
    have f : near r u r.chosen u.chosen :=
      ⟨rfl,rfl,fun _ => ⟨fun v => ⟨v,True.intro⟩,And.left⟩,
        ⟨fun v => ((l.only _ l.chosen True.intro).2 v).elim,fun v => v.2.2.elim⟩⟩
    have G := (agreeAt em j True.intro j.chosen x.1 a1 w).mp ((nearMatch l j f d x).mp p)
    have T := ((censusReads em j True.intro 0 b (a+1) j.chosen).mp G).2
    exact ((T 0 (Nat.zero_lt_succ _)).2 z).2.2.elim
  · exact .inr t

theorem exactBearer (em : EM) (n : a < 2^m) (u : b ≤ a+1) (e h k : Nat) :
    expressible (census m 0 b (a+1)) e h k ↔
      b ≤ h ∧ a+1+b ≤ e+h ∧ 1 ≤ k ∧ (b=0 ∨ 2 ≤ k) := by
  constructor
  · rintro ⟨p,y,v,z,w⟩
    obtain ⟨j,t,g,f⟩ := clipCost m p
    have x : fits m e h k (clip m p) :=
      ⟨⟨j,Nat.le_trans (Nat.le_of_eq t) y,Nat.le_trans (Nat.le_of_eq g) v⟩,
        Nat.le_trans (Nat.le_of_eq f) z⟩
    have l := (censusPrice m 0 b (a+1)).1
    exact ⟨bearerEss em n u x (clipSame l w),
      bearerCost em (a:=a+1) n u x.1 (clipSame l w),
      bearerNesting em ⟨x.1.1,x.2⟩ (clipSame l w)⟩
  · rintro ⟨t,y,j,f⟩
    have z := censusPrice m e b (a+1)
    refine ⟨census m e b (a+1),?_,?_,?_,sameCensus em m _ _ _ _⟩
    · rw [censusEx]; exact Nat.min_le_right _ _
    · rw [z.2.2.1,Nat.min_eq_right u]; exact enoughEss t y
    · rcases f with v|v
      · exact Nat.le_trans (z.2.2.2.2 v) j
      · exact Nat.le_trans z.2.2.2.1 v

end Cell

#print axioms Cell.atPacked
#print axioms Cell.bearerCost
#print axioms Cell.bearerNesting
#print axioms Cell.exactBearer
