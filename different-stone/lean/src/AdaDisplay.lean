import Instrument

/- Ada's display.  Reuses the exact two tables, the possession clause,
   the restricted quantifiers and the six clauses of Whose necessity?
   No finite truth table is substituted for the second-order definition. -/
namespace AdaDisplay
open TheoremIV Bearer Who Scene Shade
abbrev Table := Who → Scene → Shade
def model := At (Everyone Who Scene) Beacon now

def redSomewhere (q : Table) (w : Scene) : Bool :=
  decide (q Ada w = red ∨ q Ben w = red ∨ q Beacon w = red)

theorem faithful (q : Table) (w : Scene) :
    redSomewhere q w = true ↔ ∃ x, q x w = red := by
  unfold redSomewhere
  rw [decide_eq_true_eq]
  constructor
  · rintro (e|e|e)
    · exact ⟨Ada,e⟩
    · exact ⟨Ben,e⟩
    · exact ⟨Beacon,e⟩
  · rintro ⟨x,e⟩
    cases x with
    | Ada => exact Or.inl e
    | Ben => exact Or.inr (Or.inl e)
    | Beacon => exact Or.inr (Or.inr e)

/- The bit rides on both ordinary lamps. The gold beacon remains a
   constant reference. No decision about intrinsicality is assumed. -/
def ordinary (q : Table) (x : Who) (w : Scene) :=
  (q x w, if x = Beacon then false else redSomewhere q w)
def universal (q : Table) (x : Who) (w : Scene) := (q x w, redSomewhere q w)
def badged (q : Table) (x : Who) (w : Scene) :=
  (q x w, if x = Ada then some (redSomewhere q w) else none)

theorem nowSame : ordinary Relay Ada now = ordinary Loose Ada now := rfl

theorem hereIsInsufficient :
    ¬ ∃ f : Shade × Bool → Prop, ∀ q : Table,
      (q = Relay ∨ q = Loose) →
        (Flag model q Ada now ↔ f (ordinary q Ada now)) := by
  rintro ⟨f,ok⟩
  have h := (ok Relay (.inl rfl)).mp verdicts.1
  rw [nowSame] at h
  exact verdicts.2 ((ok Loose (.inr rfl)).mpr h)

theorem allScenes (q : Table) (h : q = Relay ∨ q = Loose) :
    Flag model q Ada now ↔ ∀ w, (ordinary q Ada w).2 = true := by
  rw [direct]
  have r : q Ada now = red := by rcases h with rfl | rfl <;> rfl
  rw [r]
  constructor
  · intro ret w
    obtain ⟨y,_,e⟩ := ret w trivial
    exact (faithful q w).mpr ⟨y,e⟩
  · intro good v _
    obtain ⟨y,e⟩ := (faithful q v).mp (good v)
    exact ⟨y,trivial,e⟩

theorem fixedSix (q : Table) (h : q = Relay ∨ q = Loose) :
    Six model (Admit q) ∧ Six model (Admit (ordinary q)) ∧
    Six model (Admit (badged q)) := by
  have g : ∀ w, q Beacon w = q Beacon now := by
    intro w; rcases h with rfl | rfl <;> cases w <;> rfl
  exact ⟨(fixedVote ..).mpr (fun w => ⟨Beacon,trivial,g w⟩),
    (fixedVote ..).mpr (fun w => ⟨Beacon,trivial,Prod.ext (g w) rfl⟩),
    (fixedVote ..).mpr (fun w => ⟨Beacon,trivial,Prod.ext (g w) rfl⟩)⟩

theorem universalFails (e : Decides) :
    ¬ Feasible (universal Loose) (Everyone Who Scene) := by
  intro h
  obtain ⟨i,_,r⟩ := (unconditional _ _ e now).mp h
  obtain ⟨y,_,p⟩ := r far
  have t : false = true := congrArg Prod.snd p
  cases t

theorem badgeFails : Flag model Relay Ada now ∧ ¬ Flag model (badged Relay) Ada now := by
  refine ⟨verdicts.1,?_⟩
  intro h
  obtain ⟨i,_,e⟩ := (direct _ _ _ _).mp h far trivial
  cases i <;> cases e

theorem preserve (q : Table) (h : q = Relay ∨ q = Loose) (x : Who) (w : Scene) :
    Flag model (ordinary q) x w ↔ Flag model q x w := by
  refine ⟨refineFlag model (fun _ _ _ _ b => congrArg Prod.fst b) x w,?_⟩
  rw [direct,direct]
  intro r v t
  obtain ⟨i,ei,eq⟩ := r v t
  refine ⟨i,ei,Prod.ext eq ?_⟩
  rcases h with rfl | rfl
  · cases i <;> cases x <;> cases v <;> cases w <;> first | rfl | cases eq
  · have only : Loose x w = gold := by
      have notred : Loose x w ≠ red := by
        intro p
        obtain ⟨y,_,b⟩ := r far trivial
        have c := b.trans p
        cases y <;> cases c
      have notblue : Loose x w ≠ blue := by
        intro p
        obtain ⟨y,_,b⟩ := r near trivial
        have c := b.trans p
        cases y <;> cases c
      cases z : Loose x w with
      | red => exact False.elim (notred z)
      | blue => exact False.elim (notblue z)
      | gold => rfl
    have who := (oneGold.2 x w).mp only
    have other := (oneGold.2 i v).mp (eq.trans only)
    subst x; subst i; rfl

end AdaDisplay

#print axioms AdaDisplay.faithful
#print axioms AdaDisplay.nowSame
#print axioms AdaDisplay.hereIsInsufficient
#print axioms AdaDisplay.allScenes
#print axioms AdaDisplay.fixedSix
#print axioms AdaDisplay.universalFails
#print axioms AdaDisplay.badgeFails
#print axioms AdaDisplay.preserve
