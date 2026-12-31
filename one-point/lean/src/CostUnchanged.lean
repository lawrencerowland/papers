import NullTests
/-! Enlarging every target outside one chosen closed piece keeps its entire comparison test and every finite threshold. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory Metric
variable {P X : Type} [TopologicalSpace P] [MetricSpace X] {j : P → Baire}
variable {T : P → X → X} {v : P → X} {c : Hue → X} {q : P}
variable [Layout] {u : P → Tape}
variable {b : Word}

theorem retained_early (c : Hue → X) (D : Set X) (b : Word) :
    readTarget c D ⊆ retained b c D := fun _ d => ⟨d.1,Or.inr d.2⟩

theorem retained_open (h : Continuous c) (b : Word) {D : Set X} (o : IsOpen D) :
    IsOpen (retained b c D) :=
  torch_clopen.2.inter (((sealed_closed b).isOpen_compl).union (o.preimage (decode_cont h)))

theorem retained_closure (c : Hue → X) (D : Set X) (b : Word) :
    closure (retained b c D) = torch := by
  refine Subset.antisymm (closure_minimal (inter_subset_left _ _) torch_clopen.1) ?_
  have a : coreLight ⊆ retained b c D := fun _ q => ⟨q.1,Or.inl fun e => q.2 e.2.1⟩
  exact core_dense ▸ closure_mono a

theorem recover_inside {K : Set Tape} {D : Set X} (a : K ⊆ retained b c D) (j : P → Baire) (q : P) :
    decoded c '' labelSet (addRow b j) q K ⊆ D := by
  rintro _ ⟨y,⟨k,d,f⟩,rfl⟩
  exact (a k).2.resolve_left fun w => w ⟨(a k).1,f,labelled_row d⟩

theorem retain_sets [SecondCountableTopology X] (a : labelledLists (addRow b j) u c (recordSets T v))
    (h : Continuous c) (e : Surjective c) (q : P) (D : Set X) :
    Chorus.found nextBit (u q) (retained b c D) ↔ Chorus.found (T q) (v q) D := by
  constructor
  · rintro ⟨K,d,r⟩
    obtain ⟨L,b,m⟩ := back_to_source a h (fun _ p => (d p).1) r
    exact ⟨L,b.trans (recover_inside d j q),m⟩
  · intro w
    obtain ⟨K,b,m⟩ := (all_targets a h e q D).mpr w
    exact ⟨K,b.trans (retained_early _ _ _),m⟩

theorem retain_bounds [SecondCountableTopology X] (a : labelledLists (addRow b j) u c (recordSets T v))
    (h : Continuous c) (e : Surjective c) (q : P) (D : Set X) (n : ℕ) :
    finiteTest nextBit (u q) (retained b c D) n ↔ finiteTest (T q) (v q) D n := by
  constructor
  · rintro ⟨x,d,r⟩
    obtain ⟨L,b,m⟩ := back_to_source a h (fun _ p => (d p).1) r
    obtain ⟨z,f⟩ := shrink_tuple (x:=decoded c ∘ x) m.2.1 (by
      rw [range_comp];exact b.trans (drop_label _ _ _ _))
    exact ⟨z,by rw [f];exact ⟨b.trans (recover_inside d j q),m⟩⟩
  · intro w
    obtain ⟨z,b,m⟩ := (all_bounds a h e q D n).mpr w
    exact ⟨z,b.trans (retained_early _ _ _),m⟩
end
end Lens

#print axioms Lens.retained_early
#print axioms Lens.retained_open
#print axioms Lens.retained_closure
#print axioms Lens.recover_inside
#print axioms Lens.retain_sets
#print axioms Lens.retain_bounds
