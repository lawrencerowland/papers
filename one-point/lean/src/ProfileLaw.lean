import AnalyticDates
/-! Exact simultaneous classification of all five families of tests. One regular open target on the fixed tape suffices, with the original clopen lamp diary held fixed. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P X : Type} [TopologicalSpace P] [TopologicalSpace X] [PolishSpace P] [PolishSpace X]
variable {x : X} {K U V : Set X} {T : X → X} {u : P → X} {a : Profile P}

theorem obligatory [CompactSpace X] (c : Continuous T) (a₀ : Minimal T)
    (o : IsOpen U) (v : Continuous u) (b : showsProfile T U u a) : coherent a := by
  have cost (n : ℕ) : a.cost n = {q | finiteTest T (u q) U n} :=
    Set.ext fun _ => (b.cost _ _).symm
  have edge (n : ℕ) : a.edgeCost n = {q | finiteTest T (u q) (closure U) n} :=
    Set.ext fun _ => (b.edgeCost _ _).symm
  constructor
  · rw [show a.inside = {q | Chorus.found T (u q) U} from Set.ext fun _ => (b.inside _).symm]
    exact open_marks c o v
  · rw [show a.dates = {q | Diary T (u q) U ∈ central} from Set.ext fun _ => (b.dates _).symm]
    exact open_diary c o v
  · rw [show a.closed = {q | Chorus.found T (u q) (closure U)} from Set.ext fun _ => (b.closed _).symm]
    exact closed_marks c isClosed_closure v
  · intro n
    rw [cost]
    exact bound c o v n
  · intro n
    rw [edge]
    exact closed_finite c isClosed_closure v n
  · exact fun _ _ h _ d => (b.cost _ _).mp (padTuple h ((b.cost _ _).mpr d))
  · exact fun _ _ h _ d => (b.edgeCost _ _).mp (padTuple h ((b.edgeCost _ _).mpr d))
  · exact fun _ d => (b.dates _).mp (Chorus.enough c o ((b.inside _).mpr d))
  · exact fun _ d => (b.closed _).mp (closure_required c ((b.dates _).mpr d))
  · intro n q d
    obtain ⟨y,h,g⟩ := (b.cost q n).mpr d
    exact (b.inside _).mp ⟨_,h,g⟩
  · intro n q d
    obtain ⟨y,h,g⟩ := (b.cost q n).mpr d
    exact (b.edgeCost _ _).mp ⟨y,h.trans subset_closure,g⟩
  · intro n q d
    obtain ⟨y,h,g⟩ := (b.edgeCost q n).mpr d
    exact (b.closed _).mp ⟨_,h,g⟩
  · exact fun _ d => (b.dates _).mp (one_in_closure c a₀ o ((b.edgeCost _ _).mpr d))

variable [Layout]

def allProfiles (U : Set Tape) :=
  ∀ {P : Type} [TopologicalSpace P] [PolishSpace P] {j : P → Baire},
    Continuous j → Injective j → ∀ a : Profile P,
      coherent a ↔ ∃ u : P → Tape, Continuous u ∧ Injective u ∧ (∀ q, u q ∈ board) ∧
        showsProfile nextBit U u a

theorem profile_law {r : ℕ → ℕ} {I : Dates} (e : alternating r I) :
    allProfiles (switchLamp r I rule₀ rule₁) := by
  intro P _ _ j v w a
  constructor
  · intro h
    obtain ⟨u,l,i,g,t⟩ := realise_profile e v w h
    exact ⟨u,l,i,fun q => (g q).1.1,t⟩
  · rintro ⟨u,l,_,_,t⟩
    haveI : PolishSpace Tape := tape_polish
    exact obligatory continuous_next tape_minimal (switch_open _ _ first_rules.1 first_rules.2) l t

theorem universal_regular :
    ∃ U : Set Tape, U ⊆ torch ∧ IsOpen U ∧ interior (closure U) = U ∧ allProfiles U := by
  obtain ⟨r,I,e⟩ := some_alternation
  exact ⟨_,(switch_sub r I rule₀ rule₁).trans (inter_subset_left _ _),
    switch_open _ _ first_rules.1 first_rules.2,
    regular_switch e first_rules.1 first_rules.2,profile_law e⟩

end
end Lens

#print axioms Lens.obligatory
#print axioms Lens.profile_law
#print axioms Lens.universal_regular
