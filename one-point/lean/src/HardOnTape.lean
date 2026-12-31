import Extremes
/-! Analytic completeness on the closed dark diary fibre. In a proper clopen filter, no Borel test even separates a single successful point from failure of the calendar test. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {P X : Type} [TopologicalSpace P] {S : Set (P × Album)}
variable {n m i k : ℕ} {H J : Album} {D : Shade}
open MeasureTheory Metric
variable {j : P → Baire} {q : P} [Layout]
variable {R : Set (P × Hue)} {z : Hue}

theorem closed_strip : IsClosed strip := by
  let f := fun (x : Tape) t => decide (t ∈ Diary nextBit x torch)
  have c : Continuous f := by
    apply continuous_pi
    intro t
    by_cases a : 0 < t
    · simp only [f,Diary,mem_setOf,a,true_and]
      exact (chooseBit torch_clopen).comp (continuous_next.iterate t)
    · simp only [f,Diary,mem_setOf,a,false_and]
      exact continuous_const
  have e : strip = torchᶜ ∩ f ⁻¹' {f (beginTape allGraph)} := by
    ext x
    simp only [strip,darkFibre,tapeCalendar,mem_setOf,mem_inter_iff,mem_compl_iff,mem_preimage,
      mem_singleton_iff,f,Set.ext_iff,funext_iff,decide_eq_decide]
  rw [e]
  exact torch_clopen.compl.1.inter (isClosed_singleton.preimage c)

def inStrip (Q : Tape → Prop) : Set Word := {w | ∃ x ∈ strip, x.val = w ∧ Q x}

theorem faithful {Q : Tape → Prop} {x : Tape} (a : x ∈ strip) :
    x.val ∈ inStrip Q ↔ Q x := by
  constructor
  · rintro ⟨y,_,e,b⟩
    exact (show y = x from Subtype.ext e) ▸ b
  · exact fun b => ⟨_,a,rfl,b⟩

theorem strip_upper {Q : Tape → Prop} (q : AnalyticSet {x : ↥strip | Q x.val}) :
    AnalyticSet (inStrip Q) := by
  let g : ↥strip → Word := fun x => x.val.val
  have e : inStrip Q = g '' {x : ↥strip | Q x.val} := by
    ext w
    constructor
    · rintro ⟨x,a,rfl,b⟩
      exact ⟨⟨x,a⟩,b,rfl⟩
    · rintro ⟨⟨x,a⟩,b,rfl⟩
      exact ⟨x,a,rfl,b⟩
  rw [e]
  exact q.image_of_continuous (continuous_subtype_val.comp continuous_subtype_val)

def oneOf (V : Shade) (x : Tape) := finiteTest nextBit x (screened V) 0
def centralOf (V : Shade) (x : Tape) := Diary nextBit x (screened V) ∈ central

theorem upper_one (o : IsClopen D) : AnalyticSet (inStrip (oneOf D)) := by
  letI : PolishSpace Tape := tape_polish
  letI : PolishSpace (↥strip) := closed_strip.polishSpace
  exact strip_upper (bound continuous_next (torch_clopen.inter (o.preimage screen_cont)).2
    continuous_subtype_val 0)

theorem upper_central (o : IsClopen D) : AnalyticSet (inStrip (centralOf D)) := by
  letI : PolishSpace Tape := tape_polish
  letI : PolishSpace (↥strip) := closed_strip.polishSpace
  exact strip_upper (observable (torch_clopen.inter (o.preimage screen_cont)) continuous_next
    continuous_subtype_val)

theorem one_gives {x : Tape} (o : IsOpen D) (l : oneOf D x) : centralOf D x := by
  obtain ⟨y,h,r⟩ := one_iff.mp l
  exact Chorus.enough continuous_next (torch_clopen.2.inter (o.preimage screen_cont))
    ⟨_,singleton_subset_iff.mpr h,r⟩

theorem chosen {x : Tape} (d : z ∈ D) (l : compulsory x z) : oneOf D x := by
  obtain ⟨y,h,rfl,t⟩ := l.1
  exact one_iff.mpr ⟨y,⟨h,d⟩,Chorus.singleton_back continuous_next tape_minimal t⟩

theorem impossible {x : Tape} (o : IsClopen D) (q : D ≠ univ)
    (a : ∀ K ⊆ torch, Chorus.carries nextBit x K → screen '' K = univ) : ¬centralOf D x := by
  intro b
  obtain ⟨K,h,t⟩ := Chorus.required continuous_next (torch_clopen.inter (o.preimage screen_cont)).1 b
  have g : screen '' K ⊆ D := image_subset_iff.mpr fun y e => (h e).2
  rw [a K (fun _ e => (h e).1) t] at g
  exact q (Subset.antisymm (subset_univ _) g)
end
end Lens

#print axioms Lens.closed_strip
#print axioms Lens.faithful
#print axioms Lens.strip_upper
#print axioms Lens.upper_one
#print axioms Lens.upper_central
#print axioms Lens.one_gives
#print axioms Lens.chosen
#print axioms Lens.impossible
