import FilmTopology
/-! One compact metrizable minimal system for every bank of graphs. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]

def hull := closure (range (fun t : ℕ => advance^[t] (reel stock)))
abbrev State := ↥hull

instance compact : CompactSpace State :=
  isCompact_iff_compactSpace.mp (show IsClosed hull from isClosed_closure).isCompact

theorem metre : MetrizableSpace State := by
  letI : MetricSpace Hue := PiNat.metricSpace (E:=fun _ => Digit)
  letI : MetricSpace Frame := metrizableSpaceMetric Frame
  haveI : MetrizableSpace Reel := UniformSpace.metrizableSpace
  infer_instance

theorem into (u : Tag) : reel u ∈ hull := by
  apply mem_closure_iff.mpr
  intro V o v
  obtain ⟨n,r⟩ := precision o v
  obtain ⟨t,_,_,d⟩ := (occurs stock u n).late 0
  exact ⟨_,r d,⟨t,rfl⟩⟩

def init (u : Tag) : State := ⟨reel u,into u⟩
theorem init_cont : Continuous init := reel_cont.subtype_mk _

theorem inward : MapsTo advance hull hull := by
  have u : advance '' hull ⊆ hull := image_closure_subset_closure_image advance_cont |>.trans
    (closure_mono (by
      rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
      exact ⟨n+1,iterate_succ_apply' _ _ _⟩))
  exact fun _ a => u (mem_image_of_mem _ a)

def step (x : State) : State := ⟨advance x.val,inward x.property⟩

theorem step_cont : Continuous step := (advance_cont.comp continuous_subtype_val).subtype_mk _

theorem ahead (x : State) (n : ℕ) : (step^[n] x).val = advance^[n] x.val :=
  (show Semiconj (@Subtype.val _ (fun x => x ∈ hull)) step advance from fun _ => rfl).iterate_right n x

theorem visit (x : State) (n : ℕ) : ∃ i : ℕ, 0 < i ∧ advance^[i] x.val ∈ patch n (reel stock) := by
  obtain ⟨m,r⟩ := occurs stock stock n
  let F := fun i : ℕ => advance^[i+1] ⁻¹' patch n (reel stock)
  have q : IsClosed (⋃ i ∈ Finset.range (m+1), F i) :=
    isClosed_biUnion_finset fun i _ => (finite_view _ _).1.preimage (advance_cont.iterate (i+1))
  have h : hull ⊆ ⋃ i ∈ Finset.range (m+1), F i := by
    refine closure_minimal ?_ q
    rintro _ ⟨j,rfl⟩
    obtain ⟨t,l,s,_,u⟩ := r (j+1)
    refine mem_iUnion₂.mpr ⟨t-(j+1),Finset.mem_range.mpr (by omega),?_⟩
    dsimp only [F]
    rw [mem_preimage,←iterate_add_apply,show t-(j+1)+1+j=t by omega]
    exact u
  obtain ⟨i,_,p⟩ := mem_iUnion₂.mp (h x.property)
  exact ⟨i+1,by omega,p⟩

theorem minimal : Minimal step := by
  rintro x U o ⟨y,e⟩
  obtain ⟨V,v,rfl⟩ := isOpen_induced_iff.mp o
  obtain ⟨_,h,i,rfl⟩ := mem_closure_iff.mp y.property _ v e
  obtain ⟨n,b⟩ := precision (v.preimage (advance_cont.iterate i)) h
  obtain ⟨j,l,q⟩ := visit x n
  refine ⟨i+j,by omega,?_⟩
  rw [mem_preimage,ahead,iterate_add_apply]
  exact b q

end
end Lens

#print axioms Lens.metre
#print axioms Lens.into
#print axioms Lens.init_cont
#print axioms Lens.inward
#print axioms Lens.step_cont
#print axioms Lens.ahead
#print axioms Lens.visit
#print axioms Lens.minimal
