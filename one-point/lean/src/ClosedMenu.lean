import PredictionLamp
/-! If countably many reports all contain a possible answer at every input, they may all be forced to include every colour at the same input. The unique answer there can be set by an additional Borel rule. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {x : Script} {z : Hue} {h : Script → Word}
variable {D : Shade}

abbrev Reports := ℕ → Script → Shade
def missed (M : Reports) (x : Script) (n : ℕ) :=
  sample n.unpair.2 ∉ M n.unpair.1 x

def firstMiss (M : Reports) (x : Script) (n : ℕ) :=
  missed M x n ∧ ∀ m, m < n → ¬missed M x m

def chooseDigit (M : Reports) (h : Script → Word) (x : Script) (i : ℕ) :=
  decide ((∃ n, firstMiss M x n ∧ spell (sample n.unpair.2) i = true) ∨
    ((∀ m, ¬missed M x m) ∧ h x i = true))

variable {M : Reports} {n : ℕ}
def transparentReports (M : Reports) :=
  ∀ i j, MeasurableSet {x | sample j ∈ M i x}

theorem missing_choice (v : transparentReports M) (b : byBits h) : byBits (chooseDigit M h) := by
  intro i
  simp only [chooseDigit,decide_eq_true_eq,setOf_or]
  have d (n) : MeasurableSet {x | missed M x n} := (v _ _).compl
  have e (n) : MeasurableSet {x | firstMiss M x n} :=
    bAnd (d n) (bAll fun m => bImp (MeasurableSet.const _) (d m).compl)
  exact MeasurableSet.union (bEx fun n => bAnd (e n) (MeasurableSet.const _))
    (bAnd (bAll fun m => (d m).compl) (b i))

theorem missing_digit (b : firstMiss M x n) (h : Script → Word) :
    paintWord (chooseDigit M h x) = sample n.unpair.2 := by
  have e : chooseDigit M h x = spell (sample n.unpair.2) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [chooseDigit,decide_eq_true_eq]
    constructor
    · rintro (⟨m,t,d⟩|⟨q,_⟩)
      · have a : m = n := le_antisymm (le_of_not_gt fun u => t.2 n u b.1)
          (le_of_not_gt fun u => b.2 m u t.1)
        rwa [←a]
      · exact (q n b.1).elim
    · exact fun w => Or.inl ⟨n,b,w⟩
  rw [e,spells]

theorem no_missing (h : Script → Word) (d : ∀ i, paintWord (chooseDigit M h x) ∈ M i x) :
    (∀ i j, sample j ∈ M i x) ∧ chooseDigit M h x = h x := by
  have y : ∀ n, ¬missed M x n := by
    by_contra! g
    let n := Nat.find g
    have b : firstMiss M x n := ⟨Nat.find_spec g,fun m p => Nat.find_min g p⟩
    have v := d n.unpair.1
    rw [missing_digit b] at v
    exact b.1 v
  constructor
  · intro i j
    simpa [missed] using y (Nat.pair i j)
  · funext i
    apply Bool.eq_iff_iff.mpr
    simp only [chooseDigit,decide_eq_true_eq,firstMiss,y,not_false_eq_true,implies_true,
      true_and,false_and,exists_false,false_or]

theorem entire_report (d : IsClosed D) (e : ∀ j, sample j ∈ D) : D = univ := by
  apply eq_univ_of_forall
  intro y
  apply all_digits d
  intro n
  obtain ⟨j,b⟩ := sampled n y
  exact ⟨_,e j,b⟩
end
end Lens

#print axioms Lens.missing_choice
#print axioms Lens.missing_digit
#print axioms Lens.no_missing
#print axioms Lens.entire_report
