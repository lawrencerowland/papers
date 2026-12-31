import OneBit
/-! The exact binary colour relation of single companions can be any analytic relation. The upper bound works for all compact metrizable minimal systems with a continuous display and an open lamp. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {P X : Type} [TopologicalSpace P] {S : Set (P × Album)}
variable {n m i k : ℕ} {H J : Album} {D : Shade}
open MeasureTheory Metric
variable {j : P → Baire} {q : P} [Layout]
variable {R : Set (P × Hue)} {z : Hue}

theorem mate_upper [TopologicalSpace X] [CompactSpace X] [PolishSpace X] [PolishSpace P]
    {T : X → X} {L : Set X} {c : X → Hue} {u : P → X} (t : Continuous T)
    (m : Minimal T) (l : IsOpen L) (d : Continuous c) (v : Continuous u) :
    AnalyticSet {p : P × Hue | mate T L c (u p.1) p.2} := by
  letI : MeasurableSpace ((P × Hue) × (Fin 1 → X)) := borel _
  letI : BorelSpace ((P × Hue) × (Fin 1 → X)) := ⟨rfl⟩
  let W := tupleOK T L (u ∘ Prod.fst : P × Hue → X) 0 ∩
    {p : (P × Hue) × (Fin 1 → X) | c (p.2 0) = p.1.2}
  have h : MeasurableSet W := (tupleBorel t l (v.comp continuous_fst) 0).inter
    (isClosed_eq (d.comp ((continuous_apply _).comp continuous_snd)) continuous_fst.snd).measurableSet
  have y (r : Fin 1 → X) : range r = {r 0} := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      rw [Subsingleton.elim i 0];exact rfl
    · rintro rfl;exact mem_range_self _
  have b : {p : P × Hue | mate T L c (u p.1) p.2} = Prod.fst '' W := by
    ext p
    constructor
    · rintro ⟨z,g,e,q⟩
      refine ⟨(p,fun _ => z),⟨⟨fun _ => g,(finite_basis _ _ _).mp ?_⟩,e⟩,rfl⟩
      rw [y]
      exact Chorus.singleton_back t m q
    · rintro ⟨⟨p,r⟩,⟨⟨a,w⟩,e⟩,rfl⟩
      have f := (finite_basis _ _ _).mpr w
      change Chorus.carries _ _ (range r) at f
      rw [y] at f
      exact ⟨_,a 0,e,Chorus.singleton_forward f⟩
  rw [b]
  exact h.analyticSet.image_of_continuous continuous_fst

theorem any_colour [PolishSpace P] (v : Continuous j) (w : Injective j) (R : Set (P × Hue)) :
    (∃ f : P → Tape, Continuous f ∧ (∀ x, f x ∈ strip) ∧
      ∀ x z, mate nextBit torch screen (f x) z ↔ (x,z) ∈ R) ↔ AnalyticSet R := by
  constructor
  · rintro ⟨f,c,_,d⟩
    letI : PolishSpace Tape := tape_polish
    rw [show R = {p : P × Hue | mate nextBit torch screen (f p.1) p.2} from
      Set.ext fun p => (d _ _).symm]
    exact mate_upper continuous_next tape_minimal torch_clopen.2 screen_cont c
  · intro a
    obtain ⟨f,c,e,_,d⟩ := alone v w a
    exact ⟨f,c,fun _ => (e _).2,d⟩
end
end Lens

#print axioms Lens.mate_upper
#print axioms Lens.any_colour
