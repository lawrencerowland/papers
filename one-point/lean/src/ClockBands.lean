import SharedBands
import CutCarriers
/-! The tape realises the date bands by clopen sets of lamp positions. Every union has no carrier at the initial phase. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {k l i j t n m a : ℕ} {x y z : Tape} {K U V : Set Tape} {A B : Bank}
variable {r : ℕ → ℕ} {I J : Dates}

def layer (r : ℕ → ℕ) (n : ℕ) : Set Tape := torch ∩ (cut (r n) \ cut (r (n+1)))
def layers (r : ℕ → ℕ) (I : Dates) := ⋃ n ∈ I, layer r n
def litCut := torch ∩ alignedStarts

theorem clock_chain_law : chainLaw clockSize := by
  refine ⟨fun n => ?_,fun _ _ b => clock_chain b⟩
  rw [clockSize]
  have := grows n
  omega

theorem torch_initial : torch ⊆ cut 0 := by
  intro x b
  apply mem_closure_iff.mpr
  intro V o w
  obtain ⟨i,_,l,s⟩ := tape_minimal origin _ (o.inter torch_clopen.2) ⟨x,w,b⟩
  exact ⟨_,l,i,no_extra (x:=origin) (α:=reel (dark allGraph)) rfl s,rfl⟩

theorem read_cut (b : x ∈ alignedStarts) (n t : ℕ) :
    nextBit^[t] x ∈ cut n ↔ clockSize n ∣ t :=
  ⟨fun a => phase_test continuous_next tape_minimal bulb_cont (clock_pos n) (exact_clock n)
    (mem_iInter.mp b n) rfl a,fun h => power_shift continuous_next h (mem_iInter.mp b n)⟩

theorem layer_clopen (r : ℕ → ℕ) (n : ℕ) : IsClopen (layer r n) :=
  torch_clopen.inter ((exact_cut _).diff (exact_cut _))

theorem layers_open (r : ℕ → ℕ) (I : Dates) : IsOpen (layers r I) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => (layer_clopen _ _).2

theorem across_layers (b : x ∈ alignedStarts) (r : ℕ → ℕ) (I : Dates) :
    Diary nextBit x (layers r I) = Diary nextBit x torch ∩ allot (clockSize ∘ r) I := by
  ext t
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨i,e,l,a,g⟩ := mem_iUnion₂.mp h
    exact ⟨⟨p,l⟩,i,e,(read_cut b _ _).mp a,fun u => g ((read_cut b _ _).mpr u)⟩
  · rintro ⟨⟨p,l⟩,i,e,a,g⟩
    exact ⟨p,mem_iUnion₂.mpr ⟨i,e,l,(read_cut b _ _).mpr a,fun u => g ((read_cut b _ _).mp u)⟩⟩

theorem all_outside (r : ℕ → ℕ) (I : Dates) : layers r I ⊆ torch \ alignedStarts := by
  intro y w
  obtain ⟨i,_,b,_,e⟩ := mem_iUnion₂.mp w
  exact ⟨b,fun z => e (mem_iInter.mp z _)⟩

theorem none_outside (b : x ∈ alignedStarts) (d : U ⊆ alignedStartsᶜ) :
    ¬ Chorus.found nextBit x U := by
  rintro ⟨K,g,p⟩
  obtain ⟨y,v,z⟩ := (trim_cut b p).2.1
  exact d (g v) z

theorem no_layer_marks (b : x ∈ alignedStarts) (r : ℕ → ℕ) (I : Dates) :
    ¬ Chorus.found nextBit x (layers r I) :=
  none_outside b (fun _ q => (all_outside r I q).2)

theorem separate_layers (g : StrictMono r) (h : Disjoint I J) :
    Disjoint (layers r I) (layers r J) := by
  apply Set.disjoint_left.mpr
  intro y e d
  obtain ⟨i,u,_,a,p⟩ := mem_iUnion₂.mp e
  obtain ⟨j,v,_,b,q⟩ := mem_iUnion₂.mp d
  rcases lt_trichotomy i j with l|l|l
  · exact p (cut_down (g.monotone l) b)
  · exact Set.disjoint_left.mp h u (l.symm ▸ v)
  · exact q (cut_down (g.monotone l) a)

theorem all_layers (e : r 0 = 0) (g : StrictMono r) : layers r univ = torch \ alignedStarts := by
  refine Subset.antisymm (all_outside _ _) ?_
  rintro y ⟨l,b⟩
  by_contra w
  have a (n : ℕ) : y ∈ cut (r n) := by
    induction n with
    | zero => rw [e];exact torch_initial l
    | succ n ih =>
      by_contra h
      exact w (mem_iUnion₂.mpr ⟨n,mem_univ _,l,ih,h⟩)
  exact b (mem_iInter.mpr fun n => cut_down (g.id_le n) (a n))

end
end Lens

#print axioms Lens.clock_chain_law
#print axioms Lens.torch_initial
#print axioms Lens.read_cut
#print axioms Lens.layer_clopen
#print axioms Lens.layers_open
#print axioms Lens.across_layers
#print axioms Lens.all_outside
#print axioms Lens.none_outside
#print axioms Lens.no_layer_marks
#print axioms Lens.separate_layers
#print axioms Lens.all_layers
