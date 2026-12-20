import Essence

/- Restricted property fragment only. One individual exists at every world
   and every world sees every other. Property quantifiers range over the
   admitted predicates below. The extension to a typed object
   language is treated separately in Symmetries through Binary. The
   example cannot be a Henkin model of the ambient HOL embedding. -/
namespace Cylinders

abbrev World := { b : Nat → Bool // ∃ i, b i = true }
abbrev Pred := World → Prop

def Agree (n : Nat) (u v : World) := ∀ i, i < n → u.val i = v.val i
def Admitted (p : Pred) := ∃ n, ∀ u v, Agree n u v → (p u ↔ p v)
def Zeros (n : Nat) (w : World) := ∀ i, i < n → w.val i = false
def Pos (p : Pred) := ∃ n, ∀ w, Zeros n w → p w

def spike (n : Nat) : World :=
  ⟨fun i => decide (i = n), n, by simp⟩

theorem quiet (n : Nat) : Zeros n (spike n) := by
  intro i hi
  simp [spike, Nat.ne_of_lt hi]

theorem possible {p : Pred} (hp : Pos p) : ∃ w, p w := by
  obtain ⟨n,hn⟩ := hp
  exact ⟨_, hn _ (quiet n)⟩

theorem up {p q : Pred} (hp : Pos p) (h : ∀ w, p w → q w) : Pos q := by
  obtain ⟨n,hn⟩ := hp
  exact ⟨n, fun w hw => h w (hn w hw)⟩

theorem meet {p q : Pred} (hp : Pos p) (hq : Pos q) :
    Pos (fun w => p w ∧ q w) := by
  obtain ⟨n,hn⟩ := hp
  obtain ⟨m,hm⟩ := hq
  exact ⟨n+m, fun w hw => ⟨hn w fun i hi => hw i (by omega),
                            hm w fun i hi => hw i (by omega)⟩⟩

theorem admittedMeet {p q : Pred} (hp : Admitted p) (hq : Admitted q) :
    Admitted (fun w => p w ∧ q w) := by
  obtain ⟨n,hn⟩ := hp
  obtain ⟨m,hm⟩ := hq
  exact ⟨n+m, fun u v h => and_congr (hn u v fun i hi => h i (by omega))
                                      (hm u v fun i hi => h i (by omega))⟩

theorem admittedNot {p : Pred} (hp : Admitted p) :
    Admitted (fun w => ¬ p w) := by
  obtain ⟨n,hn⟩ := hp
  exact ⟨n, fun u v h => not_congr (hn u v h)⟩

theorem complement {p : Pred} (hp : Admitted p) :
    Pos (fun w => ¬ p w) ↔ ¬ Pos p := by
  constructor
  · intro h g
    obtain ⟨n,hn⟩ := meet h g
    exact (hn _ (quiet n)).1 (hn _ (quiet n)).2
  · intro h
    obtain ⟨n,hn⟩ := hp
    refine ⟨n, ?_⟩
    intro v hv pv
    exact h ⟨n, fun w hw =>
      (hn v w (fun i hi => (hv i hi).trans (hw i hi).symm)).mp pv⟩

def coord (i : Nat) (b : Bool) : Pred := fun w => w.val i = b

theorem test (i : Nat) (b : Bool) : Admitted (coord i b) :=
  ⟨i+1, fun u v h => by unfold coord; rw [h i (by omega)]⟩

def G (w : World) := ∀ p, Admitted p → Pos p → p w

theorem noG (w : World) : ¬ G w := by
  obtain ⟨i,hi⟩ := w.property
  intro h
  have hf : w.val i = false :=
    h _ (test i false) ⟨i+1, fun v hv => hv i (by omega)⟩
  simp [hi] at hf

theorem gAdmitted : Admitted G :=
  ⟨0, fun u v _ => ⟨fun h => (noG u h).elim, fun h => (noG v h).elim⟩⟩

theorem gNotPositive : ¬ Pos G := by
  intro h
  obtain ⟨w,hw⟩ := possible h
  exact noG w hw

-- Scott's exemplification requirement is included in Essence.
def Essence (p : Pred) (w : World) :=
  p w ∧ ∀ q, Admitted q → q w → ∀ v, p v → q v

def NE (w : World) := ∀ p, Admitted p → Essence p w → ∀ v, p v

-- Flip an unseen bit while keeping a known 1.
theorem noEssence (w : World) {p : Pred} (hp : Admitted p) :
    ¬ Essence p w := by
  obtain ⟨n,hn⟩ := hp
  obtain ⟨i,hi⟩ := w.property
  let j := n+i+1
  let v : World :=
    ⟨fun k => if k = j then !w.val k else w.val k,
      i, by simp [show i ≠ j by omega, hi]⟩
  have h : Agree n w v := by
    intro k hk
    simp [v, show k ≠ j by omega]
  intro e
  have hv : v.val j = w.val j :=
    e.2 _ (test j (w.val j)) rfl v ((hn w v h).mp e.1)
  simp [v] at hv

theorem necessary (w : World) : NE w :=
  fun _ hp e => False.elim (noEssence w hp e)

theorem nePositive : Pos NE := ⟨0, fun w _ => necessary w⟩

theorem neAdmitted : Admitted NE :=
  ⟨0, fun u v _ => ⟨fun _ => necessary v, fun _ => necessary u⟩⟩

end Cylinders

#print axioms Cylinders.complement
#print axioms Cylinders.noG
#print axioms Cylinders.noEssence
#print axioms Cylinders.nePositive

-- Check the concrete fragment against exactly the same assumptions as
-- the equivalence in Essence.lean, including the closure conditions.
namespace Cylinders
open TheoremIV Restricted

def scene : Model Unit World where
  R _ _ := True
  E _ _ := True
  P X _ := Pos (X ())

def allows (X : Property Unit World) := Admitted (X ())

theorem no_godlike (w : World) : ¬ Godlike scene allows () w :=
  fun g => noG w fun p a h => g (fun _ => p) a h

theorem empty_ess (w : World) (p : Property Unit World) (a : allows p) :
    ¬ Restricted.Essence scene allows p () w := by
  intro e
  apply noEssence w a
  exact ⟨e.1,fun q b h v hv => e.2 (fun _ => q) b h v trivial () trivial hv⟩

theorem nec (w : World) : Necessary scene allows () w :=
  fun p a e => (empty_ess w p a e).elim

theorem laws : Laws scene allows where
  neg _ a := admittedNot a
  meet _ _ a b := admittedMeet a b
  absence X a := by
    obtain ⟨n,h⟩ := a
    refine ⟨n,fun u v e => not_congr ?_⟩
    constructor
    · rintro ⟨⟨⟩,_,t⟩
      exact ⟨(),trivial,(h u v e).mp t⟩
    · rintro ⟨⟨⟩,_,t⟩
      exact ⟨(),trivial,(h u v e).mpr t⟩
  g := ⟨0, fun u v _ => ⟨fun h => (no_godlike u h).elim,fun h => (no_godlike v h).elim⟩⟩
  ne := ⟨0, fun u v _ => ⟨fun _ => nec v,fun _ => nec u⟩⟩
  ax1 _ _ _ _ _ p q := Cylinders.meet p q
  ax2a _ _ a := (complement a).symm
  ax2b _ _ _ h _ _ := h
  ax3 _ := ⟨0,fun w _ => nec w⟩
  ax4 _ _ _ _ _ p h := up p fun w => h w trivial () trivial

theorem restricted_example :
    Laws scene allows ∧ B scene ∧ LocallyFinite scene ∧
    ∀ w, ¬ ∃ v, scene.R w v ∧ ∃ x, scene.E x v ∧ Godlike scene allows x v := by
  refine ⟨laws, fun _ _ _ => trivial, fun _ => ⟨[()],fun x _ => by cases x; simp⟩, ?_⟩
  rintro _ ⟨v,_,⟨⟩,_,g⟩
  exact no_godlike v g

end Cylinders

#print axioms Cylinders.restricted_example
