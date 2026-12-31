import TrackLifts
/-! Transfer of the complete family of original target tests to one unrestricted binary lamp. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory Metric
variable {P X : Type} [TopologicalSpace P] [MetricSpace X] {j : P → Baire}
variable {T : P → X → X} {v : P → X} {c : Hue → X} {q : P}
variable [Layout] {u : P → Tape}

theorem back_to_source (a : labelledLists j u c (recordSets T v)) (h : Continuous c)
    {K : Set Tape} (b : K ⊆ torch) (w : Chorus.carries nextBit (u q) K) :
    Chorus.found (T q) (v q) (decoded c '' labelSet j q K) := by
  obtain ⟨y,r,m⟩ := keep_label a h b w
  exact ⟨_,m,r⟩

theorem lifts [SecondCountableTopology X] (a : labelledLists j u c (recordSets T v))
    {L : Set X} (b : Chorus.carries (T q) (v q) L) {V : Set Hue}
    (l : IsClosed V) (d : L ⊆ c '' V) :
    ∃ g : Hue → Tape, Continuous g ∧ LeftInverse (rightTrack ∘ screen) g ∧
      (∀ z, identityOf (g z) = graphOf (j q)) ∧ (∀ z, decoded c (g z) = c z) ∧
      range g ⊆ torch ∧ Chorus.carries nextBit (u q) (g '' V) := by
  obtain ⟨y,rfl⟩ := enumerate b.1 b.2.1
  exact on_track a (y:=y) b l (subset_closure.trans d)

theorem all_targets [SecondCountableTopology X] (a : labelledLists j u c (recordSets T v))
    (h : Continuous c) (e : Surjective c) (q : P) (D : Set X) :
    Chorus.found nextBit (u q) (readTarget c D) ↔ Chorus.found (T q) (v q) D := by
  constructor
  · rintro ⟨K,d,r⟩
    obtain ⟨L,b,m⟩ := back_to_source a h (fun _ p => (d p).1) r
    exact ⟨L,(b.trans (drop_label _ _ _ _)).trans (image_subset_iff.mpr fun _ p => (d p).2),m⟩
  · rintro ⟨L,b,r⟩
    obtain ⟨g,_,_,_,f,l,m⟩ :=
      lifts a r (r.1.preimage h) (by rw [image_preimage_eq _ e])
    refine ⟨_,fun y d => ⟨l (image_subset_range _ _ d),?_⟩,m⟩
    obtain ⟨k,p,rfl⟩ := d
    exact show decoded c (g k) ∈ D by rw [f k];exact b p

theorem all_bounds [SecondCountableTopology X] (a : labelledLists j u c (recordSets T v))
    (h : Continuous c) (e : Surjective c) (q : P) (D : Set X) (n : ℕ) :
    finiteTest nextBit (u q) (readTarget c D) n ↔ finiteTest (T q) (v q) D n := by
  constructor
  · rintro ⟨x,d,r⟩
    obtain ⟨L,b,m⟩ := back_to_source a h (fun _ p => (d p).1) r
    have w := b.trans (drop_label _ _ _ _)
    obtain ⟨z,f⟩ := shrink_tuple (x:=decoded c ∘ x) m.2.1 (by rw [range_comp];exact w)
    exact ⟨z,by rw [f];exact ⟨w.trans (image_subset_iff.mpr fun _ p => (d p).2),m⟩⟩
  · rintro ⟨x,b,r⟩
    choose l f using fun i => e (x i)
    have s : c '' range l = range x := by rw [← range_comp,show c ∘ l = x from funext f]
    obtain ⟨g,_,_,_,t,w,k⟩ := lifts a r (finite_range l).isClosed s.ge
    refine ⟨g ∘ l,?_⟩
    rw [range_comp]
    refine ⟨fun y d => ⟨w (image_subset_range _ _ d),?_⟩,k⟩
    obtain ⟨z,⟨i,rfl⟩,rfl⟩ := d
    exact show decoded c (g (l i)) ∈ D by rw [t _,f i];exact b (mem_range_self _)
end
end Lens

#print axioms Lens.back_to_source
#print axioms Lens.lifts
#print axioms Lens.all_targets
#print axioms Lens.all_bounds
