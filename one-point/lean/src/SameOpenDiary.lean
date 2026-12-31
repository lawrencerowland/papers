import PositiveDays
import OneMachine
/-! All these enlarged targets contain the same dense open part of the lamp. Their positive diaries agree for all settings. They keep all original comparison questions. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory Metric
variable {P X : Type} [TopologicalSpace P] [MetricSpace X] {j : P → Baire}
variable {T : P → X → X} {v : P → X} {c : Hue → X} {q : P}
variable [Layout] {u : P → Tape}

def coreLight := torch ∩ screen ⁻¹' hiddenColoursᶜ
def enlarged (c : Hue → X) (D : Set X) := torch ∩ (screen ⁻¹' hiddenColoursᶜ ∪ decoded c ⁻¹' D)

theorem core_open : IsOpen coreLight := torch_clopen.2.inter (hidden_closed.isOpen_compl.preimage screen_cont)
theorem core_dense : closure coreLight = torch := by
  refine Subset.antisymm (closure_minimal (inter_subset_left _ _) torch_clopen.1) ?_
  intro x b
  apply _root_.mem_closure_iff.mpr
  intro V o d
  obtain ⟨t,p,a,h⟩ := tape_minimal (beginTape allGraph) (V ∩ torch) (o.inter torch_clopen.2)
    ⟨x,d,b⟩
  exact ⟨_,a,h,never_seen (mem_range_self _) p h⟩

theorem enlarge_open (h : Continuous c) {D : Set X} (o : IsOpen D) : IsOpen (enlarged c D) :=
  torch_clopen.2.inter ((hidden_closed.isOpen_compl.preimage screen_cont).union
    (o.preimage (decode_cont h)))

theorem enlarge_diary {x : Tape} (a : x ∈ board) (c : Hue → X) (D : Set X) :
    Diary nextBit x (enlarged c D) = tapeCalendar := by
  rw [←(on_board a).2]
  exact Set.ext fun _ => ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,Or.inl (never_seen a h.1 h.2)⟩⟩

theorem old_inside (c : Hue → X) (D : Set X) : readTarget c D ⊆ enlarged c D :=
  fun _ b => ⟨b.1,Or.inr b.2⟩

theorem decoded_inside {K : Set Tape} {D : Set X} (a : K ⊆ enlarged c D) (j : P → Baire) (q : P) :
    decoded c '' labelSet j q K ⊆ D := by
  rintro _ ⟨y,⟨b,_,f⟩,rfl⟩
  exact (a b).2.resolve_left fun w => w f

theorem enlarge_sets [SecondCountableTopology X] (a : labelledLists j u c (recordSets T v))
    (h : Continuous c) (e : Surjective c) (q : P) (D : Set X) :
    Chorus.found nextBit (u q) (enlarged c D) ↔ Chorus.found (T q) (v q) D := by
  constructor
  · rintro ⟨K,d,r⟩
    obtain ⟨L,b,m⟩ := back_to_source a h (fun _ p => (d p).1) r
    exact ⟨L,b.trans (decoded_inside d j q),m⟩
  · intro w
    obtain ⟨K,b,m⟩ := (all_targets a h e q D).mpr w
    exact ⟨K,b.trans (old_inside _ _),m⟩

theorem enlarge_bounds [SecondCountableTopology X] (a : labelledLists j u c (recordSets T v))
    (h : Continuous c) (e : Surjective c) (q : P) (D : Set X) (n : ℕ) :
    finiteTest nextBit (u q) (enlarged c D) n ↔ finiteTest (T q) (v q) D n := by
  constructor
  · rintro ⟨x,d,r⟩
    obtain ⟨L,b,m⟩ := back_to_source a h (fun _ p => (d p).1) r
    obtain ⟨z,f⟩ := shrink_tuple (x:=decoded c ∘ x) m.2.1 (by
      rw [range_comp];exact b.trans (drop_label _ _ _ _))
    exact ⟨z,by rw [f];exact ⟨b.trans (decoded_inside d j q),m⟩⟩
  · intro w
    obtain ⟨z,b,m⟩ := (all_bounds a h e q D n).mpr w
    exact ⟨z,b.trans (old_inside _ _),m⟩
end
end Lens

#print axioms Lens.core_open
#print axioms Lens.core_dense
#print axioms Lens.enlarge_open
#print axioms Lens.enlarge_diary
#print axioms Lens.old_inside
#print axioms Lens.decoded_inside
#print axioms Lens.enlarge_sets
#print axioms Lens.enlarge_bounds
