import Construct

/- Equal truth at every actual point of every six-premise model.
   For a ≥ 1 this is the entire trade-off for the family requireAll.
   The two counts are upper limits on occurrences in the formula tree. -/
namespace Cell
open Plan Preimage TheoremIV
variable {m e h k : Nat} {r u : Table (Sign m)} {s t : Sign m} {q d : Phrase}
variable {a b : Nat}

def price (a b e h : Nat) : Nat → Prop
  | 0 => False
  | 1 => b ≤ 1 ∧ a ≤ e
  | 2 => b ≤ e+1 ∨ (1 ≤ e ∧ a+b < e+h)
  | _+3 => True

theorem rewritePrice (em : EM) (n : a < 2^m) (j : 1 ≤ a) (u : b ≤ a+1)
    (e h k : Nat) :
    rendition m a b e h k ↔ b ≤ h ∧ a+b ≤ e+h ∧ price a b e h k := by
  constructor
  · intro x
    refine ⟨requiredEss em n u x,requiredCost em n u x,?_⟩
    match k with
    | 0 => exact (Nat.not_succ_le_zero _ (needsLayer em n j u x)).elim
    | 1 =>
      exact ⟨Nat.le_of_not_lt (fun r => unseenSecond em n j r x (.inl (Nat.le_refl _))),
        oneNeeds em n x⟩
    | 2 =>
      rcases Nat.lt_or_ge (e+1) b with r|r
      · have t := Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le e)) r
        have f : 1 ≤ e := by
          rcases Nat.eq_or_lt_of_le (Nat.zero_le e) with v|v
          · exact (unseenSecond em n j t x (.inr ⟨Nat.le_refl _,v.symm⟩)).elim
          · exact v
        exact Or.inr ⟨f,surcharge em n u x r⟩
      · exact Or.inl r
    | _+3 => exact True.intro
  · rintro ⟨w,y,d⟩
    match k with
    | 0 => exact False.elim d
    | 1 => exact directBuild em u w y (.inr (.inr ⟨Nat.le_refl _,d⟩))
    | 2 =>
      rcases Nat.lt_or_ge (e+1) b with r|r
      · have t := Or.resolve_left d (Nat.not_le_of_lt r)
        exact pooledBuild em u w t.2 t.1 r
      · exact directBuild em u w y (.inr (.inl ⟨Nat.le_refl _,r⟩))
    | i+3 => exact directBuild em u w y (.inl (Nat.le_add_left 3 i))

theorem noTrade (em : EM) (n : a < 2^m) (u : 2 ≤ b) (v : b ≤ a+1) (h : Nat) :
    ¬rendition m a b 0 h 2 := by
  have j := Nat.le_of_succ_le_succ (Nat.le_trans u v)
  exact fun x => unseenSecond em n j u x (.inr ⟨Nat.le_refl _,rfl⟩)

theorem fiveRewrite (em : EM) :
    rendition 1 1 2 0 3 3 ∧ (∀ h, ¬ rendition 1 1 2 0 h 2) ∧
    (∀ e h, rendition 1 1 2 e h 2 ↔ 1 ≤ e ∧ 2 ≤ h) := by
  have w := rewritePrice (m:=1) (a:=1) (b:=2) em (by decide) (by decide) (by decide)
  refine ⟨(w 0 3 3).mpr ⟨by decide,by decide,True.intro⟩,
    fun h => noTrade em (by decide) (by decide) (by decide) h,?_⟩
  intro e h
  constructor
  · intro x
    obtain ⟨p,_,t⟩ := (w e h 2).mp x
    exact ⟨Or.elim t Nat.le_of_succ_le_succ And.left,p⟩
  · rintro ⟨z,t⟩
    exact (w _ _ _).mpr ⟨t,Nat.add_le_add z t,Or.inl (Nat.succ_le_succ z)⟩

theorem pooledExample (em : EM) :
    rendition 2 3 4 0 7 3 ∧
    (∀ h, ¬ rendition 2 3 4 0 h 2) ∧
    ¬rendition 2 3 4 1 6 2 ∧ rendition 2 3 4 1 7 2 ∧
    ¬rendition 2 3 4 2 5 2 ∧ rendition 2 3 4 2 6 2 ∧
    rendition 2 3 4 3 4 2 := by
  have w := rewritePrice (m:=2) (a:=3) (b:=4) em (by decide) (by decide) (by decide)
  refine ⟨(w _ _ _).mpr ⟨by decide,by decide,True.intro⟩,
    fun h => noTrade em (by decide) (by decide) (by decide) h,?_,?_,?_,?_,?_⟩
  · rw [w]; change ¬ (4 ≤ 6 ∧ 7 ≤ 7 ∧ (4 ≤ 2 ∨ 1 ≤ 1 ∧ 7 < 7)); decide
  · exact (w _ _ _).mpr ⟨by decide,by decide,Or.inr ⟨by decide,by decide⟩⟩
  · rw [w]; change ¬ (4 ≤ 5 ∧ 7 ≤ 7 ∧ (4 ≤ 3 ∨ 1 ≤ 2 ∧ 7 < 7)); decide
  · exact (w _ _ _).mpr ⟨by decide,by decide,Or.inr ⟨by decide,by decide⟩⟩
  · exact (w _ _ _).mpr ⟨by decide,by decide,Or.inl (by decide)⟩

end Cell

#print axioms Cell.price
#print axioms Cell.rewritePrice
#print axioms Cell.noTrade
#print axioms Cell.fiveRewrite
#print axioms Cell.pooledExample
