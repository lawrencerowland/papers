import Fibre
open Function Set TopologicalSpace
open scoped Classical
noncomputable section
namespace FiniteSums
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {T : X → X} {S : Y → Y} {U : Z → Z} {M N : Set X} {x : X} {y : Y}

theorem Feedback_min [CompactSpace X] (a : Feedback.Minimal T) (x : X) : lives T x := by
  refine ⟨univ,⟨⟨⟨x,mem_univ _⟩,isClosed_univ,fun _ _ => mem_univ _⟩,?_⟩,mem_univ _⟩
  intro K d _
  obtain ⟨y,h⟩ := d.nonempty
  have b : range (fun i : ℕ+ => T^[i.val] y) ⊆ K := by
    rintro z ⟨i,rfl⟩
    exact d.forward.iterate i.val h
  exact Subset.antisymm (subset_univ _) (by
    have e := closure_minimal b d.closed
    rwa [(a y).closure_eq] at e)

theorem minSystem.cover [CompactSpace X] [T2Space X] (e : minSystem T M) (c : Continuous T)
    {O : Set X} (o : IsOpen O) (b : x ∈ M) (d : x ∈ O) :
    M ⊆ ⋃ i : ℕ+, T^[i.val] ⁻¹' O := by
  intro z u
  by_contra w
  let D := {v | ∀ i : ℕ+, T^[i.val] v ∉ O}
  have l : z ∈ D := fun i h => w (mem_iUnion.mpr ⟨i,h⟩)
  have k : IsClosed D := by
    have t : D = ⋂ i : ℕ+, T^[i.val] ⁻¹' Oᶜ := by ext; simp [D]
    rw [t]
    exact isClosed_iInter fun _ => o.isClosed_compl.preimage (c.iterate _)
  have v : M ∩ D = M := by
    apply e.full _ _ (inter_subset_left _ _)
    refine ⟨⟨z,u,l⟩,e.closedPart.closed.inter k,fun y h => ⟨e.closedPart.forward h.1,?_⟩⟩
    intro i
    rw [← iterate_succ_apply]
    exact h.2 ⟨i.val+1,Nat.succ_pos _⟩
  have q : T '' M = M := by
    apply e.full _ _ e.closedPart.forward.image_subset
    refine ⟨e.closedPart.nonempty.image T,(e.closedPart.closed.isCompact.image c).isClosed,?_⟩
    rintro _ ⟨y,h,rfl⟩
    exact ⟨T y,e.closedPart.forward h,rfl⟩
  obtain ⟨y,g,m⟩ := (show x ∈ T '' M from q.symm ▸ b)
  have a : y ∈ D := (v.ge g).2
  apply a 1
  change T y ∈ O
  rwa [m]

theorem frequent [CompactSpace X] [T2Space X] (a : lives T x) (c : Continuous T)
    {O : Set X} (o : IsOpen O) (d : x ∈ O) :
    Feedback.visits T x O ∈ Feedback.syndetic := by
  obtain ⟨M,e,b⟩ := a
  let Z := fun i : ℕ+ => T^[i.val] ⁻¹' O
  have o' : ∀ i, IsOpen (Z i) := fun i => o.preimage (c.iterate i.val)
  obtain ⟨s,h⟩ := e.closedPart.closed.isCompact.elim_finite_subcover Z o' (e.cover c o b d)
  refine ⟨s.sup (fun i => i.val)+1,fun n => ?_⟩
  obtain ⟨i,t,v⟩ := mem_iUnion₂.mp (h (e.closedPart.forward.iterate n b))
  have f : i.val ≤ s.sup (fun i => i.val) := Finset.le_sup (f:=fun i => i.val) t
  have j := i.pos
  refine ⟨⟨i.val+n,by omega⟩,?_,show n ≤ i.val+n by omega,
    show i.val+n < n+(s.sup (fun i => i.val)+1) by omega⟩
  change T^[i.val+n] x ∈ O
  rw [iterate_add_apply]
  exact v

end FiniteSums

#print axioms FiniteSums.Feedback_min
#print axioms FiniteSums.minSystem.cover
#print axioms FiniteSums.frequent
