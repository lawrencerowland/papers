import SecondProgramme
import CompactAnalytic
/-! The full relative classification with separate controls for diary truth and compact entry. The first control alone determines every finite entrance price. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {S : Set (P × Album)} {j : P → Baire}
variable {q : P} {H : Album} {n m k i : ℕ} {D E : Shade}
variable (key₀ : Word)
variable [Layout] {x : Tape} {u : P → Tape}
variable {a : Profile P} {B : ℕ → Set (P × Hue)}
variable {R : Set (P × Hue)} {z y : Hue} {r : ℕ → ℕ}
variable {X : Type} [TopologicalSpace X] {T : X → X} {f : P → X} {O : Hue → Set X}
variable {w : P → Tape}
variable {C : Set (P × Hue × Hue)} {l b : Hue} {V : Hue → Hue → Set X}
variable {K L : Set Tape}


def jointlySecond (V : Hue → Hue → Set X) :=
  IsOpen {p : (Hue × Hue) × X | p.2 ∈ V p.1.1 p.1.2}

theorem second_required [CompactSpace X] [PolishSpace X] [PolishSpace P]
    (c : Continuous T) (m : Minimal T) (u : Continuous f) (o : jointlySecond V)
    (s : showsSecond T V f a R B C) : secondLaw a R B C := by
  have p (z w : Hue) : IsOpen (V z w) := IsOpen.preimage (show
    Continuous (fun y : X => ((z,w),y)) from continuous_const.prod_mk continuous_id) o
  constructor
  · have j : jointLight (fun z => V z 0) := IsOpen.preimage
      (show Continuous (fun d : Hue × X => ((d.1,(0:Hue)),d.2)) from
        (continuous_fst.prod_mk continuous_const).prod_mk continuous_snd) o
    exact required_costs c m u j (s.1 0)
  · let W (d : P × Hue × Hue) := V d.2.1 d.2.2
    have b : IsOpen {d : (P × Hue × Hue) × X | d.2 ∈ W d.1} :=
      IsOpen.preimage (continuous_fst.snd.prod_mk continuous_snd) o
    have e : C = {d : P × Hue × Hue | compactEntry T (f d.1) (W d)} :=
      Set.ext fun _ => (s.2 _ _ _).symm
    rw [e]
    exact compact_analytic c b (u.comp continuous_fst)
  · intro q z w h
    apply (s.2 _ _ _).mp
    rcases h with i|b
    · obtain ⟨K,d,a⟩ := (((s.1 w).1 z).inside q).mpr i
      exact ⟨K,d.trans subset_closure,a,fun _ _ v => ⟨0,fun _ j => ⟨v j,d j⟩⟩⟩
    obtain ⟨n,l⟩ := mem_iUnion.mp b
    obtain ⟨y,d,h⟩ := ((s.1 w).2 n q z).mpr l
    exact ⟨_,d,h⟩
  · intro q z w e
    obtain ⟨K,_,h,d⟩ := (s.2 q z w).mpr e
    exact (((s.1 w).1 z).dates q).mp (approach_success c (p _ _) h d)

def allSecond (V : Hue → Hue → Set Tape) :=
  ∀ {P : Type} [TopologicalSpace P] [PolishSpace P] {j : P → Baire},
    Continuous j → Injective j → ∀ (a : Profile P) (R : Set (P × Hue))
      (B : ℕ → Set (P × Hue)) (C : Set (P × Hue × Hue)),
      secondLaw a R B C ↔ ∃ u : P → Tape, Continuous u ∧ Injective u ∧ (∀ q, u q ∈ board) ∧
        showsSecond nextBit V u a R B C

theorem exactly_second (d : largeSteps r) : allSecond (secondTarget key₀ r) := by
  intro P _ _ j v w a R B C
  refine ⟨programme_second key₀ d v w,?_⟩
  rintro ⟨u,c,_,_,s⟩
  haveI : PolishSpace Tape := tape_polish
  exact second_required continuous_next tape_minimal c (second_open key₀ _) s

def secondEvidence (O : Hue → Set Tape) (V : Hue → Hue → Set Tape) :=
  jointlySecond V ∧
  (∀ z w, V z w ⊆ O z ∧ closure (V z w) = closure (O z)) ∧
  (∀ z y w, frontier (V z w) = frontier (V y w)) ∧
  (∀ x ∈ alignedStarts, ∀ z y w g W, identicalMarks x (V z w ∩ W) (V y g ∩ W) ∧
    identicalMarks x (closure (V z w) ∩ W) (closure (V y g) ∩ W)) ∧
  (∀ x ∈ board, ∀ z w, Diary nextBit x (V z w) = Diary nextBit x (O z)) ∧
  (∀ x z w n, entryCost nextBit x (V z w) n ↔ entryCost nextBit x (O z) n) ∧
  (∀ x z w H, observes nextBit x (V z w) H ↔ observes nextBit x (O z) H)

theorem comparable (d : largeSteps r) : secondEvidence (dialTarget r) (secondTarget key₀ r) := by
  refine ⟨second_open key₀ _,fun z w => ⟨inter_subset_left _ _,same_outer key₀ _ _ _⟩,second_boundary key₀ d,
    fun _ e z y w g W => second_static key₀ d z y w g e W,fun _ e z w => second_diary key₀ _ z w e,
    fun x z w => second_finite key₀ d z w x,fun x z w H => ?_⟩
  exact ⟨selected_order continuous_next tape_minimal ((same_dial d).2.1 z).2.1
    (same_outer key₀ _ _ _).subset x H,selected_order continuous_next tape_minimal
    (second_opens key₀ r z w) (same_outer key₀ _ _ _).symm.subset x H⟩

theorem two_controls :
    ∃ (O : Hue → Set Tape) (V : Hue → Hue → Set Tape), sameEvidence O ∧ allDials O ∧
      allPricesAtDial O ∧ secondEvidence O V ∧ allSecond V := by
  obtain ⟨r,g⟩ := wide_clock
  exact ⟨_,_,same_dial g,exact_dial g,exact_dial_prices g,comparable (fun _ => false) g,exactly_second (fun _ => false) g⟩
end
end Lens

#print axioms Lens.second_required
#print axioms Lens.exactly_second
#print axioms Lens.comparable
#print axioms Lens.two_controls
