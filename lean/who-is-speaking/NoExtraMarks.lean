import Rewrite

/- A proposed synonym is tested under every valuation. Interpret every
   fresh mark as truth and specialise the synonym accordingly. -/
namespace Cell
open Plan Preimage TheoremIV
variable {m e h k : Nat} {r u : Table (Sign m)} {s t : Sign m} {q d : Phrase}
variable {a b : Nat}

def clip (m : Nat) : Phrase → Phrase
  | .atom i => if i < m then .atom i else .yes
  | .yes => .yes
  | .oppositeOf p => .oppositeOf (clip m p)
  | .both p q => .both (clip m p) (clip m q)
  | .can p => .can (clip m p)
  | .positive p => .positive (clip m p)
  | .essence p => .essence (clip m p)
  | .existsNow p => .existsNow (clip m p)
  | .bearer => .bearer
  | .necessary => .necessary

theorem clipCost (m : Nat) (p : Phrase) :
    uses m (clip m p) ∧ exCost (clip m p) = exCost p ∧
    essCost (clip m p) = essCost p ∧ depth (clip m p) = depth p := by
  induction p with
  | yes | necessary | bearer => exact ⟨True.intro,rfl,rfl,rfl⟩
  | atom i =>
    rw [clip]
    rcases Nat.lt_or_ge i m with b|b
    · rw [if_pos b]; exact ⟨b,rfl,rfl,rfl⟩
    · rw [if_neg (Nat.not_lt_of_ge b)]; exact ⟨True.intro,rfl,rfl,rfl⟩
  | oppositeOf _ h | can _ h | positive _ h | existsNow _ h | essence _ h =>
    rw [clip,exCost,essCost,depth,exCost,essCost,depth,h.2.1,h.2.2.1,h.2.2.2]
    exact ⟨h.1,rfl,rfl,rfl⟩
  | both _ _ h f =>
    rw [clip,exCost,essCost,depth,exCost,essCost,depth,h.2.1,h.2.2.1,h.2.2.2,f.2.1,f.2.2.1,f.2.2.2]
    exact ⟨⟨h.1,f.1⟩,rfl,rfl,rfl⟩

theorem clipOld (x : uses m q) : clip m q = q := by
  induction q with
  | yes | necessary | bearer => rfl
  | atom i => exact if_pos (show i < m from x)
  | oppositeOf _ f | can _ f | positive _ f | existsNow _ f | essence _ f =>
    rw [clip,f x]
  | both _ _ f g => rw [clip,f x.1,g x.2]

theorem clipMeaning {D W : Type} (M : Model D W) (V : Nat → Property D W)
    (m : Nat) (p : Phrase) : interpret M V (clip m p) =
    interpret M (fun i => if i < m then V i else fun _ _ => True) p := by
  induction p with
  | yes | necessary | bearer => rfl
  | atom i =>
    rw [clip,interpret]
    rcases Nat.lt_or_ge i m with b|b
    · rw [if_pos b,if_pos b]; rfl
    · rw [if_neg (Nat.not_lt_of_ge b),if_neg (Nat.not_lt_of_ge b)]; rfl
  | oppositeOf _ f | can _ f | positive _ f | existsNow _ f | essence _ f =>
    rw [clip,interpret,interpret,f]
  | both _ _ f g => rw [clip,interpret,interpret,f,g]

theorem clipSame {p : Phrase} (x : uses m q) (w : synonymous p q) :
    synonymous (clip m p) q := by
  intro D W M z V i t l
  have y := clipMeaning M V m q
  rw [clipOld x] at y
  rw [clipMeaning,y]
  exact w M z _ i t l

def expressible (q : Phrase) (e h k : Nat) :=
  ∃ p, exCost p ≤ e ∧ essCost p ≤ h ∧ depth p ≤ k ∧ synonymous p q

theorem noBenefit (m a b e h k : Nat) :
    expressible (requireAll m 0 b a) e h k ↔ rendition m a b e h k := by
  constructor
  · rintro ⟨p,v,z,y,w⟩
    obtain ⟨u,t,f,g⟩ := clipCost m p
    exact ⟨clip m p,⟨⟨u,Nat.le_trans (Nat.le_of_eq t) v,Nat.le_trans (Nat.le_of_eq f) z⟩,
      Nat.le_trans (Nat.le_of_eq g) y⟩,clipSame (accounts m 0 b a).1 w⟩
  · rintro ⟨p,⟨⟨_,v,z⟩,y⟩,w⟩
    exact ⟨p,v,z,y,w⟩

theorem exactRewrite (em : EM) (n : a < 2^m) (j : 1 ≤ a) (u : b ≤ a+1)
    (e h k : Nat) :
    expressible (requireAll m 0 b a) e h k ↔ b ≤ h ∧ a+b ≤ e+h ∧ price a b e h k :=
  (noBenefit m a b e h k).trans (rewritePrice em n j u e h k)

end Cell

#print axioms Cell.clip
#print axioms Cell.clipCost
#print axioms Cell.clipOld
#print axioms Cell.clipMeaning
#print axioms Cell.clipSame
#print axioms Cell.expressible
#print axioms Cell.noBenefit
#print axioms Cell.exactRewrite
