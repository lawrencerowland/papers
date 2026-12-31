import RowReturns
import PairCriterion
/-! The shift on the orbit closure is minimal. The initial row is a compact plan under a clopen lamp. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {g h : Hue} {y z : RowLabel} {F G : RowLabel → RowLabel}
variable {s v w : Dressed} {A B : Dressed → Dressed} {d : ℕ}
variable {U V : Set RowWord} {D : Set Dressed} {u : RowWord}

theorem row_minimal : Minimal rowStep := by
  rintro x W w ⟨z,v⟩
  obtain ⟨U,o,rfl⟩ := isOpen_induced_iff.mp w
  obtain ⟨_,g,j,rfl⟩ := mem_closure_iff.mp z.property U o v
  have a := o.preimage (rowShift_cont.iterate j)
  obtain ⟨V,e,l,h⟩ := normal_exists_closure_subset isClosed_singleton a
    (singleton_subset_iff.mpr (show sequenceOf (bare seedLabel) ∈ rowShift^[j] ⁻¹' U from g))
  obtain ⟨m,r⟩ := see_label e (singleton_subset_iff.mp l) (bare seedLabel)
  let F := fun i : ℕ => rowShift^[i+1] ⁻¹' closure V
  have q : IsClosed (⋃ i ∈ Finset.range (m+1), F i) :=
    isClosed_biUnion_finset fun i _ => isClosed_closure.preimage (rowShift_cont.iterate _)
  have k : rowHull ⊆ ⋃ i ∈ Finset.range (m+1), F i := by
    refine closure_minimal ?_ q
    rintro _ ⟨n,rfl⟩
    obtain ⟨t,b,s,_,u⟩ := r (n+1)
    refine mem_iUnion₂.mpr ⟨t-(n+1),Finset.mem_range.mpr (by omega),?_⟩
    dsimp only [F]
    rw [mem_preimage,←iterate_add_apply,show t-(n+1)+1+n=t by omega]
    exact subset_closure u
  obtain ⟨i,_,p⟩ := mem_iUnion₂.mp (k x.property)
  refine ⟨j+(i+1),by omega,?_⟩
  rw [mem_preimage,row_step,iterate_add_apply]
  exact h p

def rowLamp := {x : RowState | (x.val 0).1.1 = true}
def rowSet := rowInit '' dressedRow

theorem row_lamp_open : IsClopen rowLamp := by
  have c : Continuous (fun x : RowState => (x.val 0).1.1) :=
    continuous_fst.comp (continuous_fst.comp ((continuous_apply _).comp continuous_subtype_val))
  exact (isClopen_discrete ({true} : Set Bool)).preimage c

theorem row_dark : rowInit (bare seedLabel) ∉ rowLamp := by
  exact Bool.false_ne_true

theorem row_bright : rowSet ⊆ rowLamp := by
  rintro _ ⟨y,a,rfl⟩
  exact row_lit a.1

theorem row_carries : Chorus.carries rowStep (rowInit (bare seedLabel)) rowSet := by
  refine ⟨(dressed_compact.image rowInit_cont).isClosed,
    ⟨rowInit (bare (pin 0)),mem_image_of_mem _ (bare_in (Or.inr ⟨0,rfl⟩))⟩,fun W w a => ?_⟩
  obtain ⟨U,o,rfl⟩ := isOpen_induced_iff.mp w
  have b : sequenceOf '' dressedRow ⊆ U := by
    rintro _ ⟨y,p,rfl⟩
    exact a (mem_image_of_mem rowInit p)
  apply (see_row o b).weaken
  rintro t ⟨d,h⟩
  refine ⟨d,?_,?_⟩
  · rw [mem_preimage,row_step]
    exact h _ (mem_insert (bare seedLabel) _)
  · rintro _ ⟨y,c,rfl⟩
    rw [mem_preimage,row_step]
    exact h _ (mem_insert_of_mem _ c)
end
end Lens

#print axioms Lens.row_minimal
#print axioms Lens.row_lamp_open
#print axioms Lens.row_dark
#print axioms Lens.row_bright
#print axioms Lens.row_carries
