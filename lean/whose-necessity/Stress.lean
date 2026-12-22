import Calibration

/- Independence of the calibration conditions. False never needs a
   finite certificate. The last test is unchanged by any finite patch. -/
namespace Bearer
open TheoremIV
def Someone : Trial Bool Bool := fun _ a => ∃ i, a i = true
def Serial : Trial Bool Bool := fun i _ => i = true
def Tail : Trial Nat Bool := fun _ a => ∀ n, ∃ j, n ≤ j ∧ a j = true

theorem noChangeRule : Twins Someone ∧ FiniteYes Someone ∧
    ¬ OneChange Someone ∧ ¬ Stable Someone := by
  have h : ¬ OneChange Someone := by
    intro f
    have e := f false (fun i => i) (fun _ => false) true (by decide)
      (by intro j n; cases j; rfl; exact (n rfl).elim)
    obtain ⟨i,p⟩ := e.mp ⟨true,rfl⟩
    cases p
  refine ⟨fun _ _ _ _ => Iff.rfl,?_,h,fun s => h (stableSingle s)⟩
  rintro _ a ⟨j,p⟩
  exact ⟨[j],fun _ m => ⟨j,(m j (List.Mem.head _)).trans p⟩⟩

theorem noDuplicateRule : OneChange Serial ∧ FiniteYes Serial ∧ ¬ Twins Serial := by
  have s : Stable Serial := fun _ _ _ _ => Iff.rfl
  refine ⟨stableSingle s,stableFinite s,?_⟩
  intro h
  have k := (h false true (fun _ => false) rfl).mpr rfl
  cases k

theorem beyondList (l : List Nat) : ∃ m, ∀ j, j ∈ l → j < m := by
  induction l with
  | nil => exact ⟨0,fun _ a => by cases a⟩
  | cons i l ih =>
    obtain ⟨m,h⟩ := ih
    refine ⟨max m (i+1),?_⟩
    intro j p
    cases p with
    | head => exact Nat.le_max_right _ _
    | tail _ t => exact Nat.lt_of_lt_of_le (h j t) (Nat.le_max_left _ _)

theorem farther (a b : Nat → Bool) (i : Nat)
    (s : ∀ j, j ≠ i → a j = b j) (x : Nat) (u : Tail x a) : Tail x b := by
  intro n
  obtain ⟨j,t,r⟩ := u (max n (i+1))
  have d : j ≠ i := Nat.ne_of_gt (Nat.le_trans (Nat.le_max_right _ _) t)
  exact ⟨j,Nat.le_trans (Nat.le_max_left _ _) t,(s j d).symm.trans r⟩

theorem noWitnessRule : OneChange Tail ∧ Twins Tail ∧ ¬ FiniteYes Tail ∧ ¬ Stable Tail := by
  have k : ¬ FiniteYes Tail := by
    intro f
    obtain ⟨l,h⟩ := f 0 (fun _ => true) (fun n => ⟨n,Nat.le_refl _,rfl⟩)
    obtain ⟨m,s⟩ := beyondList l
    let b := fun j => if j < m then true else false
    obtain ⟨j,t,p⟩ := h b (fun i z => if_pos (s i z)) m
    have o : b j = false := if_neg (Nat.not_lt_of_le t)
    cases p.symm.trans o
  exact ⟨fun x a b i _ h => ⟨farther a b i h x,farther b a i (fun j n => (h j n).symm) x⟩,
         fun _ _ _ _ => Iff.rfl,k,fun s => k (stableFinite s)⟩

/- Insufficient test opportunities can make a serial number look local.
   In the two available arrangements, nobody has a twin. -/
def Opposite (x w : Bool) := if x then !w else w
theorem confound :
    (∀ x y w, Opposite x w = Opposite y w → (x=true ↔ y=true)) ∧
    ¬ Admit Opposite (fun i _ => i=true) := by
  constructor
  · intro x y w
    cases x <;> cases y <;> cases w <;> decide
  · intro a
    have h := (a false false true true rfl).mpr rfl
    cases h

end Bearer

#print axioms Bearer.Someone
#print axioms Bearer.Serial
#print axioms Bearer.Tail
#print axioms Bearer.noChangeRule
#print axioms Bearer.noDuplicateRule
#print axioms Bearer.beyondList
#print axioms Bearer.farther
#print axioms Bearer.noWitnessRule
#print axioms Bearer.Opposite
#print axioms Bearer.confound
