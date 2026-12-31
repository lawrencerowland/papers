import AnyColour
/-! An arbitrary analytic set can separate the two extremes. A single point of a prescribed colour works on one side and all colours are compulsory on the other. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {P X : Type} [TopologicalSpace P] {S : Set (P × Album)}
variable {n m i k : ℕ} {H J : Album} {D : Shade}
open MeasureTheory Metric
variable {j : P → Baire} {q : P} [Layout]
variable {R : Set (P × Hue)} {z : Hue}

theorem extremes (v : Continuous j) (w : Injective j) {E : Set P} (a : AnalyticSet E) (z : Hue) :
    ∃ u : P → Tape, Continuous u ∧ ∀ x, u x ∈ board ∧ u x ∈ strip ∧
      (x ∈ E → compulsory (u x) z) ∧
      (x ∉ E → ∀ K ⊆ torch, Chorus.carries nextBit (u x) K → screen '' K = univ) := by
  let r : P → P × Hue := fun x => (x,z)
  have c : Continuous r := continuous_id.prod_mk continuous_const
  obtain ⟨u,g,d,t,h⟩ := alone v w (a.image_of_continuous c)
  refine ⟨u,g,fun x => ⟨(d x).1,(d x).2,?_,?_⟩⟩
  · intro b
    refine ⟨(h _ _).mpr ⟨x,b,rfl⟩,fun K s e => ?_⟩
    rcases (t x _).mp ⟨K,s,e,Subset.rfl⟩ with y|⟨k,l,_,_,q⟩
    · rw [y];exact mem_univ _
    · rwa [show z = k from congrArg Prod.snd q]
  · intro b K s e
    rcases (t x _).mp ⟨K,s,e,Subset.rfl⟩ with y|⟨k,_,i,p,q⟩
    · exact y
    · exact (b ((show i = x from congrArg Prod.fst q) ▸ p)).elim

theorem one_iff {X : Type} [TopologicalSpace X] {T : X → X} {L : Set X} {x : X} :
    finiteTest T x L 0 ↔ ∃ y ∈ L, Chorus.carries T x {y} := by
  have y (r : Fin 1 → X) : range r = {r 0} := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      rw [Subsingleton.elim i 0];exact rfl
    · rintro rfl;exact mem_range_self _
  constructor
  · rintro ⟨r,b,t⟩
    exact ⟨_,b (mem_range_self 0),by rwa [y] at t⟩
  · rintro ⟨z,b,t⟩
    exact ⟨fun _ => z,range_subset_iff.mpr (fun _ => b),by rw [y];exact t⟩

theorem full_precludes {q : Tape}
    (a : ∀ K ⊆ torch, Chorus.carries nextBit q K → screen '' K = univ) :
    ¬finiteTest nextBit q torch 0 := by
  intro b
  obtain ⟨y,l,c⟩ := one_iff.mp b
  have h := a _ (singleton_subset_iff.mpr l) c
  rw [image_singleton] at h
  exact singleton_proper _ h

theorem one_works {q : Tape} (b : compulsory q z) : finiteTest nextBit q torch 0 := by
  obtain ⟨y,p,_,w⟩ := b.1
  exact one_iff.mpr ⟨_,p,Chorus.singleton_back continuous_next tape_minimal w⟩
end
end Lens

#print axioms Lens.extremes
#print axioms Lens.one_iff
#print axioms Lens.full_precludes
#print axioms Lens.one_works
