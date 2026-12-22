import SpareMarks

/- At a repeated starting type no essence can hold. With no existential,
   a second layer can inspect only the bearer or this same type.
   Changing the multiplicity of another type is invisible. -/
namespace Cell
open Plan Preimage TheoremIV
variable {m e h k : Nat} {r u : Table (Sign m)} {s t : Sign m} {q d : Phrase}
variable {a b : Nat}

theorem withoutExists (l : Legal r) (j : Legal u) (g : r.chosen.wins)
    (f : u.chosen.wins) (z : near r u s s) (w : r.more s)
    (x : withinDepth m 2 q) (y : exCost q ≤ 0) : eval r q s ↔ eval u q s := by
  induction q with
  | yes | atom _ | necessary | bearer => exact flatMatch l j s _ ⟨x.1,Nat.le_refl 0⟩
  | oppositeOf _ ih => exact not_congr (ih x y)
  | both p d hp hd =>
    have t := Nat.max_le.mp x.2
    exact and_congr (hp ⟨x.1.1,t.1⟩ (Nat.le_trans (Nat.le_add_right _ (exCost d)) y))
      (hd ⟨x.1.2,t.2⟩ (Nat.le_trans (Nat.le_add_left _ (exCost p)) y))
  | can d _ => exact nearMatch l j z d ⟨x.1,Nat.le_of_succ_le_succ x.2⟩
  | positive d _ =>
    have c : near r u r.chosen u.chosen :=
      ⟨z.2.1,z.2.1,z.2.2.1,⟨fun a => ((l.only _ l.chosen g).2 a).elim,
        fun a => ((j.only _ j.chosen f).2 a).elim⟩⟩
    exact nearMatch l j c d ⟨x.1,Nat.le_of_succ_le_succ x.2⟩
  | existsNow _ _ => exact (Nat.not_succ_le_zero _ y).elim
  | essence _ _ => exact ⟨fun e => (e.2.1 w).elim,fun e => (e.2.1 (z.2.2.2.mp w)).elim⟩

theorem packedTruth (em : EM) (m a b : Nat) :
    eval (packed m) (requireAll m 0 b a) (shade m 0) :=
  (listMeaning em (legalPacked m) _ _ _ _ (.inr id)).mpr
    ⟨True.intro,rfl,fun _ _ => ⟨.inr id,fun _ => id⟩⟩

theorem unseenSecond (em : EM) (n : a < 2^m) (j : 1 ≤ a)
    (u : 1 < b) (x : rendition m a b e h k) :
    ¬ (k ≤ 1 ∨ (k ≤ 2 ∧ e=0)) := by
  obtain ⟨p,c,w⟩ := x
  let r := packed m
  let v := room r (fun _ => True) (fun t => t ≠ shade m 1)
  let s := shade m 0
  have l := legalPacked m
  have f : Legal v := roomOK l True.intro True.intro
  have m0 : 0 < 2^m := Nat.pow_pos (Nat.succ_pos 1)
  have m1 := Nat.lt_of_le_of_lt j n
  have neq : s ≠ shade m 1 := fun t => Nat.zero_ne_one (separate m0 m1 t)
  have lose : ¬s.wins := id
  have y : v.present s := ⟨.inr id,True.intro⟩
  have two : v.more s := ⟨y,fun t => lose (t.symm ▸ (show r.chosen.wins from True.intro)),neq⟩
  have z : near r v s s := ⟨rfl,rfl,fun _ => ⟨fun g => ⟨g,True.intro⟩,And.left⟩,
    ⟨fun _ => two,fun _ => id⟩⟩
  have b1 := (accounts m 0 b a).1
  have o : eval r p s :=
    (agreeAt em l True.intro (.inr id) c.1.1 b1 w).mpr (packedTruth em m a b)
  intro h0
  have d : eval v p s := by
    rcases h0 with h0|⟨h0,d⟩
    · exact (nearMatch l f z p ⟨c.1.1,Nat.le_trans c.2 h0⟩).mp o
    · exact (withoutExists (q:=p) l f True.intro True.intro z id
        ⟨c.1.1,Nat.le_trans c.2 h0⟩ (Nat.le_trans c.1.2.1 (Nat.le_of_eq d))).mp o
  have P := (agreeAt em f True.intro y c.1.1 b1 w).mp d
  have R := (listMeaning em f 0 b a s y).mp P
  exact ((R.2.2 1 j).2 u).2.2 rfl

end Cell

#print axioms Cell.withoutExists
#print axioms Cell.packedTruth
#print axioms Cell.unseenSecond
