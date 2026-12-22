import Joint
import Colour

namespace Cell
open Preimage Plan
variable {m : Nat}

def bits : (m : Nat) → Nat → Nat → Bool
  | 0, _, _ => false
  | n+1, x, j => if j = n then decide (2^n ≤ x)
      else bits n (if x < 2^n then x else x - 2^n) j

def shade (m i : Nat) : Sign m := ⟨fun j => bits m i j.val = true,False⟩

theorem earlierBits (n i j : Nat) (h : j < n) :
    bits (n+1) i j = bits n (if i < 2^n then i else i-2^n) j := by
  rw [bits, if_neg (Nat.ne_of_lt h)]

theorem finalBit (n i : Nat) : bits (n+1) i n = true ↔ 2^n ≤ i := by
  rw [bits,if_pos rfl]
  exact ⟨of_decide_eq_true,decide_eq_true⟩

theorem reduceHalf {n i : Nat} (h : i < 2^(n+1)) :
    (if i < 2^n then i else i-2^n) < 2^n := by
  rw [Nat.pow_succ,Nat.mul_two] at h
  rcases Nat.lt_or_ge i (2^n) with a | a
  · rw [if_pos a]; exact a
  · rw [if_neg (Nat.not_lt_of_ge a)]
    apply Nat.lt_of_add_lt_add_right
    rw [Nat.sub_add_cancel a]
    exact h

theorem bitsSeparate (m : Nat) (x y : Nat) (a : x < 2^m) (b : y < 2^m)
    (h : ∀ j, j < m → (bits m x j = true ↔ bits m y j = true)) : x = y := by
  induction m generalizing x y with
  | zero =>
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a)).trans
      (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ b)).symm
  | succ n ih =>
    have f := (finalBit n x).symm.trans ((h _ (Nat.lt_succ_self n)).trans (finalBit n y))
    have z := ih _ _ (reduceHalf a) (reduceHalf b) (fun j e => by
      have d := h j (Nat.lt_succ_of_lt e)
      rw [earlierBits _ _ _ e,earlierBits _ _ _ e] at d
      exact d)
    rcases Nat.lt_or_ge x (2^n) with k | k
    · have g := Nat.lt_of_not_ge (fun v => Nat.not_le_of_lt k (f.mpr v))
      rw [if_pos k,if_pos g] at z
      exact z
    · rw [if_neg (Nat.not_lt_of_ge k),if_neg (Nat.not_lt_of_ge (f.mp k))] at z
      exact (Nat.sub_add_cancel k).symm.trans ((congrArg (fun t => t + 2^n) z).trans
        (Nat.sub_add_cancel (f.mp k)))

theorem separate {i j : Nat} (a : i < 2^m) (b : j < 2^m)
    (h : shade m i = shade m j) : i = j := by
  apply bitsSeparate m _ _ a b
  intro t g
  exact iff_of_eq (congrArg (fun w => w.marks ⟨t,g⟩) h)

def bitTest (m i j : Nat) :=
  if bits m i j then Phrase.atom j else Phrase.oppositeOf (.atom j)
def paint (m i : Nat) : Nat → Phrase
  | 0 => .oppositeOf .bearer
  | j+1 => .both (paint m i j) (bitTest m i j)

theorem paintPlain (i k : Nat) (b : k ≤ m) :
    uses m (paint m i k) ∧ cost (paint m i k) = 0 ∧ essCost (paint m i k) = 0 := by
  induction k with
  | zero => exact ⟨True.intro,rfl,rfl⟩
  | succ n h =>
    obtain ⟨a,u,v⟩ := h (Nat.le_of_succ_le b)
    rw [paint,cost,essCost,u,v]
    unfold bitTest
    cases bits m i n <;> exact ⟨⟨a,b⟩,rfl,rfl⟩

theorem readsBit {r : Table (Sign m)} (h : Legal r)
    (i j : Nat) (e : j < m) (t : Sign m) :
    eval r (bitTest m i j) t ↔ (t.marks ⟨j,e⟩ ↔ bits m i j = true) := by
  have z : r.tick j t ↔ t.marks ⟨j,e⟩ := by
    rw [h.lightOK]
    exact lightBit t ⟨j,e⟩
  unfold bitTest
  cases bits m i j with
  | false =>
    exact ⟨fun u => ⟨fun a => (u (z.mpr a)).elim,fun v => by cases v⟩,
      fun p a => by cases p.mp (z.mp a)⟩
  | true =>
    exact ⟨fun u => ⟨fun _ => rfl,fun _ => z.mp u⟩,fun p => z.mpr (p.mpr rfl)⟩

theorem paintReads {r : Table (Sign m)} (h : Legal r)
    (i k : Nat) (e : k ≤ m) (t : Sign m) :
    eval r (paint m i k) t ↔ ¬t.wins ∧ agreesTo k t (shade m i) := by
  induction k with
  | zero =>
    change (¬r.winner t) ↔ _
    rw [h.winOK]
    exact ⟨fun v => ⟨v,fun _ a => (Nat.not_lt_zero _ a).elim⟩,fun z => z.1⟩
  | succ n ih =>
    change (eval r (paint m i n) t ∧ eval r (bitTest m i n) t) ↔ _
    rw [ih (Nat.le_of_succ_le e),readsBit h _ _ e]
    constructor
    · rintro ⟨⟨a,b⟩,u⟩
      refine ⟨a,?_⟩
      intro j w
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ w) with g | g
      · have v : j = (⟨n,e⟩ : Fin m) := Fin.eq_of_val_eq g
        subst j
        exact u
      · exact b _ g
    · exact fun p => ⟨⟨p.1,fun j a => p.2 _ (Nat.lt_succ_of_lt a)⟩,
        p.2 ⟨n,e⟩ (Nat.lt_succ_self _)⟩

theorem paintName (m i : Nat) : names (shade m i) (paint m i m) := by
  refine ⟨(paintPlain _ _ (Nat.le_refl _)).1,?_⟩
  intro r h t
  rw [paintReads h _ _ (Nat.le_refl _)]
  constructor
  · rintro ⟨z,k⟩
    exact sameSign (fun j => k j j.isLt) ⟨z,False.elim⟩
  · rintro rfl
    exact ⟨id,fun _ _ => Iff.rfl⟩

end Cell

#print axioms Cell.bits
#print axioms Cell.shade
#print axioms Cell.earlierBits
#print axioms Cell.finalBit
#print axioms Cell.reduceHalf
#print axioms Cell.bitsSeparate
#print axioms Cell.separate
#print axioms Cell.bitTest
#print axioms Cell.paint
#print axioms Cell.paintPlain
#print axioms Cell.readsBit
#print axioms Cell.paintReads
#print axioms Cell.paintName
