import Bench

/- Raw colour, complete isolated response, and the displayed example. -/
namespace Bearer
open TheoremIV
open Shade Who Scene
variable {D W C : Type}

theorem identicalRanges (q : D → W → Shade) : Admit (BenchReadings q) = Admit q := by
  funext X
  apply propext
  constructor
  · intro h x w y v e
    exact h _ _ _ _ ((colourSensor).mpr e)
  · intro h x w y v e
    exact h _ _ _ _ ((colourSensor).mp e)

theorem protocols : ExactMenu (BenchReadings Relay) Replies ∧ ExactMenu (BenchReadings Loose) Replies :=
  ⟨calibratedButton (fun i v c => iff_of_eq (congrFun (exactOptions.1 i v) c)),
   calibratedButton (fun i v c => iff_of_eq (congrFun (exactOptions.2 i v) c))⟩

theorem possibilityIsInsufficient :
    Six (Cluster Relay (Everyone Who Scene) gold) (Admit (BenchReadings Relay)) ∧
    Six (Cluster Loose (Everyone Who Scene) gold) (Admit (BenchReadings Loose)) ∧
    Flag (Cluster Relay (Everyone Who Scene) gold) (BenchReadings Relay) Ada now ∧
    ¬ Flag (Cluster Loose (Everyone Who Scene) gold) (BenchReadings Loose) Ada now := by
  unfold Flag
  rw [identicalRanges,identicalRanges]
  exact ⟨indicatorLaws.1,indicatorLaws.2,verdicts⟩

theorem noBatch : ¬ Batch Relay := by
  intro h
  obtain ⟨v,p,l⟩ := h now red blue (by
    intro i f
    rw [exactOptions.1 i now,f]
    unfold Mechanism
    decide)
  have j := p Ada rfl
  have k := l Ben (by decide)
  cases v
  · cases j
  · cases j
  · cases k

/- If the present and one other world exhaust the system, holding all
   individual options fixed also fixes that other world. -/
theorem twoWorlds {q r : D → W → C} {w z : W} (h : ∀ i, r i w = q i w)
    (t : ∀ v, v=w ∨ v=z) (p : Menu q = Menu r) : q = r := by
  funext i v
  rcases t v with l|l
  · subst v
    exact (h i).symm
  subst v
  have f : Menu r i (q i z) := by rw [← p]; exact ⟨z,rfl⟩
  have k : Menu q i (r i z) := by rw [p]; exact ⟨z,rfl⟩
  obtain ⟨u,d⟩ := f
  obtain ⟨s,b⟩ := k
  rcases t u with a|a
  · subst u
    rcases t s with m|m
    · subst s
      exact d.symm.trans ((h i).trans b)
    · subst s
      exact b
  · subst u
    exact d.symm

theorem onlyOne {q r : D → W → C} {w : W} (h : ∀ i, r i w = q i w)
    (t : ∀ v, v=w) : q = r := by
  funext i v
  rw [t v,h]

/- Two people ARE enough if the unique elected office can change hands.
   At the base false, false is red and true is gold. At true, false is
   gold and true takes red (or blue). This comparison varies the menus. -/
def Turnover (b i v : Bool) : Shade :=
  if i = v then (if v then (if b then red else blue) else red) else gold

theorem handover :
    Same (Turnover true) (Turnover false) gold false false (fun _ => False) ∧
    Recurs (Turnover true) (Everyone Bool Bool) gold ∧
    Needs (Turnover true) (Everyone Bool Bool) gold false false ∧
    ¬ Needs (Turnover false) (Everyone Bool Bool) gold false false := by
  refine ⟨⟨?_,?_,fun _ n => n.elim,?_⟩,?_,?_,?_⟩
  · intro i
    cases i <;> rfl
  · intro v
    cases v <;> rfl
  · intro i v
    cases i <;> cases v <;> decide
  · intro v
    exact ⟨!v,trivial,by cases v <;> rfl⟩
  · apply (recurrence _ _ _ _ _).mpr
    intro v
    exact ⟨v,trivial,by cases v <;> rfl⟩
  · intro h
    obtain ⟨i,_,k⟩ := (recurrence _ _ _ _ _).mp h true
    cases i <;> cases k

/- Fix the anchor. If agreement on the menus is dropped, the third
   world in the main example can be removed. -/
def Small (b : Bool) (i : Who) (v : Bool) :=
  (if b then Relay else Loose) i (if v then far else now)

theorem oneEdit :
    Same (Small true) (Small false) gold Ada false (fun _ => False) ∧
    Recurs (Small true) (Everyone Who Bool) gold ∧
    Needs (Small true) (Everyone Who Bool) gold Ada false ∧
    ¬ Needs (Small false) (Everyone Who Bool) gold Ada false := by
  refine ⟨⟨?_,?_,fun _ n => n.elim,?_⟩,?_,?_,?_⟩
  · intro i
    cases i <;> rfl
  · intro v
    cases v <;> rfl
  · intro i v
    cases i <;> cases v <;> decide
  · intro v
    exact ⟨Beacon,trivial,by cases v <;> rfl⟩
  · apply (recurrence _ _ _ _ _).mpr
    intro v
    exact ⟨if v then Ben else Ada,trivial,by cases v <;> rfl⟩
  · intro h
    obtain ⟨i,_,k⟩ := (recurrence _ _ _ _ _).mp h true
    cases i <;> cases k

end Bearer

#print axioms Bearer.identicalRanges
#print axioms Bearer.protocols
#print axioms Bearer.possibilityIsInsufficient
#print axioms Bearer.noBatch
#print axioms Bearer.twoWorlds
#print axioms Bearer.onlyOne
#print axioms Bearer.Turnover
#print axioms Bearer.handover
#print axioms Bearer.Small
#print axioms Bearer.oneEdit
