import Dynamics
open Set Function
namespace Feedback
variable {n m k l b t i j r s u v p q a d h z : ℕ}
variable {A B R E D U V : Set ℕ+}
open TopologicalSpace Topology
variable {y : Tape}
variable {X : Type*} [TopologicalSpace X] {T : X → X} {x : X} {O : Set X}

def visits (T : X → X) (x : X) (O : Set X) := {i : ℕ+ | T^[i.val] x ∈ O}

def dcS : Set (Set ℕ+) :=
  {S | ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : MetrizableSpace X)
    (T : X → X), Continuous T ∧ Minimal T ∧
    ∃ x O, IsOpen O ∧ x ∈ O ∧ visits T x O ⊆ S}

theorem gaps [CompactSpace X] (a : Minimal T) (c : Continuous T)
    (x : X) (p : IsOpen O) (v : O.Nonempty) : visits T x O ∈ syndetic := by
  let Z := fun i : ℕ+ => T^[i.val] ⁻¹' O
  have o : ∀ i, IsOpen (Z i) := fun i => p.preimage (c.iterate i.val)
  have l : univ ⊆ ⋃ i, Z i := by
    intro z _
    obtain ⟨_,r,i,rfl⟩ := dense_iff_inter_open.mp (a z) O p v
    exact mem_iUnion.mpr ⟨i,r⟩
  obtain ⟨s,h⟩ := isCompact_univ.elim_finite_subcover Z o l
  refine ⟨s.sup (fun i => i.val)+1,fun n => ?_⟩
  obtain ⟨i,b,d⟩ := mem_iUnion₂.mp (h (mem_univ (T^[n] x)))
  have e : i.val ≤ s.sup (fun i => i.val) := Finset.le_sup (f:=fun i => i.val) b
  have j := i.pos
  refine ⟨⟨i.val+n,by omega⟩,?_,show n ≤ i.val+n by omega,
    show i.val+n < n+(s.sup (fun i => i.val)+1) by omega⟩
  change T^[i.val+n] x ∈ O
  rw [iterate_add_apply]
  exact d

theorem returns_rich [CompactSpace X] (a : Minimal T) (c : Continuous T)
    (p : IsOpen O) (v : x ∈ O) : rich syndetic (visits T x O) := by
  intro E f g
  let W := O ∩ ⋂ i ∈ E, T^[i.val] ⁻¹' O
  have o : IsOpen W := by
    apply p.inter
    simpa only [Set.Finite.mem_toFinset] using
      isOpen_biInter_finset (s:=f.toFinset) (f:=fun i : ℕ+ => T^[i.val] ⁻¹' O)
        (fun i _ => p.preimage (c.iterate i.val))
  have m : x ∈ W := ⟨v,mem_iInter₂.mpr (fun _ e => g e)⟩
  refine natural_conditions.ascent (gaps a c x o ⟨x,m⟩) (fun t h => ?_)
  change T^[t.val] x ∈ W at h
  refine ⟨h.1,fun i e => ?_⟩
  change T^[i.val+t.val] x ∈ O
  rw [iterate_add_apply]
  exact mem_iInter₂.mp h.2 i e

theorem realisation (p : rich syndetic R) : R ∈ dcS := by
  obtain ⟨y,a,v,h⟩ := live p
  let x : Point y := ⟨y,a⟩
  refine ⟨Point y,inferInstance,inferInstance,inferInstance,step,step_cont,every_orbit,
    x,lit y,lit_open,v,fun i e => h i ?_⟩
  change (step^[i.val] x).val 0 = true at e
  rwa [evaluation,cut,Nat.add_zero] at e

theorem characterize : dcS = generated syndetic := by
  ext A
  constructor
  · rintro ⟨X,top,comp,_met,T,c,a,x,O,p,v,h⟩
    exact ⟨_,h,returns_rich a c p v⟩
  rintro ⟨R,d,g⟩
  obtain ⟨X,top,comp,met,T,c,a,x,O,p,v,h⟩ := realisation g
  exact ⟨X,top,comp,met,T,c,a,x,O,p,v,h.trans d⟩

end Feedback

#print axioms Feedback.gaps
#print axioms Feedback.returns_rich
#print axioms Feedback.realisation
#print axioms Feedback.characterize
