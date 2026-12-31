import JointDiary
/-! The complete relative classification. Only diary answers depend on the dial. The boundary, every further restriction, and all the physical irredundant comparison sets are held fixed. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {S : Set (P × Album)} {j : P → Baire}
variable {q : P} {H : Album} {n m k i : ℕ} {D E : Shade}
variable [Layout] {x : Tape} {u : P → Tape}
variable {a : Profile P}
variable {R : Set (P × Hue)} {z y : Hue} {r : ℕ → ℕ}
variable {X : Type} [TopologicalSpace X] {T : X → X} {f : P → X} {O : Hue → Set X}

theorem necessary_dial [CompactSpace X] [PolishSpace X] [PolishSpace P]
    (c : Continuous T) (m : Minimal T) (d : Continuous f)
    (o : jointLight O) (s : ∀ z, showsProfile T (O z) f (atDial a R z)) : dialLaw a R := by
  have e : R = {p : P × Hue | Diary T (f p.1) (O p.2) ∈ central} :=
    Set.ext fun p => ((s p.2).dates p.1).symm
  refine ⟨e.symm ▸ joint_bound c d o,fun z => obligatory c m ?_ d (s z)⟩
  have k : Continuous (fun y : X => (z,y)) := continuous_const.prod_mk continuous_id
  exact IsOpen.preimage k o

def allDials (O : Hue → Set Tape) :=
  ∀ {P : Type} [TopologicalSpace P] [PolishSpace P] {j : P → Baire},
    Continuous j → Injective j → ∀ (a : Profile P) (R : Set (P × Hue)),
      dialLaw a R ↔ ∃ u : P → Tape, Continuous u ∧ Injective u ∧ (∀ q, u q ∈ board) ∧
        ∀ z, showsProfile nextBit (O z) u (atDial a R z)

theorem exact_dial (g : largeSteps r) : allDials (dialTarget r) := by
  intro P _ _ j v w a R
  refine ⟨programme_all_dials g v w,?_⟩
  rintro ⟨u,c,_,_,s⟩
  haveI : PolishSpace Tape := tape_polish
  exact necessary_dial continuous_next tape_minimal c (dial_open r) s

def sameEvidence (O : Hue → Set Tape) :=
  jointLight O ∧ (∀ z, O z ⊆ torch ∧ IsOpen (O z) ∧ interior (closure (O z)) = O z) ∧
  (∀ z y, frontier (O z) = frontier (O y)) ∧
  (∀ x ∈ alignedStarts, ∀ z y V, identicalMarks x (O z ∩ V) (O y ∩ V) ∧
    identicalMarks x (closure (O z) ∩ V) (closure (O y) ∩ V)) ∧
  ∀ {P : Type} [TopologicalSpace P] {u : P → Tape}, Continuous u →
    (∀ q, u q ∈ alignedStarts) → ∃ w : P × Hue → Word, Continuous w ∧
      ∀ q z, days (w (q,z)) = Diary nextBit (u q) (O z)

theorem same_dial (g : largeSteps r) : sameEvidence (dialTarget r) := by
  refine ⟨dial_open _,fun z => ⟨(window_bound _ _ _ _).trans (inter_subset_left _ _),
    window_open _ first_rules.1 first_rules.2 _,
    regular_window g first_rules.1 first_rules.2 (allowance_in _)⟩,
    fun z y => ?_,fun x h z y V => every_restriction g first_rules.1 first_rules.2 _ _ h V,?_⟩
  · exact (fixed_boundary g first_rules.1 first_rules.2 (allowance_in z)).trans
      (fixed_boundary g first_rules.1 first_rules.2 (allowance_in y)).symm
  · intro P _ u c e
    exact continuous_diary g c e

theorem universal_dial : ∃ O : Hue → Set Tape, sameEvidence O ∧ allDials O := by
  obtain ⟨r,h⟩ := wide_clock
  exact ⟨dialTarget r,same_dial h,exact_dial h⟩

end
end Lens

#print axioms Lens.necessary_dial
#print axioms Lens.exact_dial
#print axioms Lens.same_dial
#print axioms Lens.universal_dial
