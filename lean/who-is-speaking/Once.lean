import Depth

namespace Cell
open Plan Preimage
variable {m : Nat} {r u : Table (Sign m)} {s t : Sign m} {d : Phrase}

def near (r u : Table (Sign m)) (s t : Sign m) :=
  s = t ∧ r.chosen = u.chosen ∧ (∀ z, r.present z ↔ u.present z) ∧ (r.more s ↔ u.more t)

theorem sameHere (em : EM) (l : Legal r) (k : Legal u) (a : atMost 1 r u s t) :
    near r u s t := by
  have e : s = t := (flatIff em l k).mp (fun d h => a d
    ⟨h.1,Nat.le_succ_of_le h.2⟩)
  subst t
  refine ⟨rfl,?_,?_,?_⟩
  · obtain ⟨d,h,b⟩ := flatName em u.chosen
    exact (h.2 r l _).mp ((a (.positive d) ⟨h.1,Nat.succ_le_succ b⟩).mpr
      ((h.2 u k _).mpr rfl))
  · intro z
    obtain ⟨d,h,b⟩ := flatName em z
    exact (askOne l h s).symm.trans
      ((a (.existsNow d) ⟨h.1,Nat.succ_le_succ b⟩).trans (askOne k h s))
  · obtain ⟨d,h,b⟩ := flatName em s
    have f := a (.essence d) ⟨h.1,Nat.succ_le_succ b⟩
    constructor
    · intro v
      exact em.dne fun w => (f.mpr ⟨(h.2 _ k s).mpr rfl,w,
        fun i _ p => (h.2 _ k i).mp p⟩).2.1 v
    · intro v
      exact em.dne fun w => (f.mp ⟨(h.2 _ l s).mpr rfl,w,
        fun i _ p => (h.2 _ l i).mp p⟩).2.1 v

theorem nearMatch (l : Legal r) (k : Legal u) (h : near r u s t) : atMost 1 r u s t := by
  rcases h with ⟨rfl,c,p,q⟩
  intro d a
  induction d with
  | yes | necessary => exact Iff.rfl
  | bearer =>
    change r.winner s ↔ u.winner s
    rw [l.winOK,k.winOK]
  | atom j =>
    change r.tick j s ↔ u.tick j s
    rw [l.lightOK,k.lightOK]
  | oppositeOf _ f => exact not_congr (f a)
  | both _ _ f g =>
    have z := Nat.max_le.mp a.2
    exact and_congr (f ⟨a.1.1,z.1⟩) (g ⟨a.1.2,z.2⟩)
  | can d _ => exact flatMatch l k s d ⟨a.1,Nat.le_of_succ_le_succ a.2⟩
  | positive d _ =>
    change eval r d r.chosen ↔ eval u d u.chosen
    rw [c]
    exact flatMatch l k _ d ⟨a.1,Nat.le_of_succ_le_succ a.2⟩
  | existsNow d _ =>
    have f := fun i => flatMatch l k i d ⟨a.1,Nat.le_of_succ_le_succ a.2⟩
    constructor
    · rintro ⟨z,b,x⟩
      exact ⟨z,(p z).mp b,(f z).mp x⟩
    · rintro ⟨z,b,x⟩
      exact ⟨z,(p z).mpr b,(f z).mpr x⟩
  | essence d _ =>
    have f := fun i => flatMatch l k i d ⟨a.1,Nat.le_of_succ_le_succ a.2⟩
    constructor
    · rintro ⟨b,x,v⟩
      exact ⟨(f s).mp b,(not_congr q).mp x,
        fun i j z => v i ((p i).mpr j) ((f i).mpr z)⟩
    · rintro ⟨b,x,v⟩
      exact ⟨(f s).mpr b,(not_congr q).mpr x,
        fun i j z => v i ((p i).mp j) ((f i).mp z)⟩

theorem nearIff (em : EM) (l : Legal r) (k : Legal u) :
    atMost 1 r u s t ↔ near r u s t := ⟨sameHere em l k,nearMatch l k⟩
end Cell

#print axioms Cell.near
#print axioms Cell.sameHere
#print axioms Cell.nearMatch
#print axioms Cell.nearIff
