import MaskedWords
/-! A limit takes all finite traces into actual membership of the compact set of marks. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {n m i : ℕ} {x y z : Tape} {K : Set Tape}

def traces (K : Set Tape) (n : ℕ) : Set Word :=
  ⋃ y ∈ K, PiNat.cylinder y.val n

theorem traces_open (K : Set Tape) (n : ℕ) : IsOpen (traces K n) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => PiNat.isOpen_cylinder _ _ _

theorem traces_of (b : y ∈ K) (n : ℕ) : y.val ∈ traces K n :=
  mem_iUnion₂.mpr ⟨_,b,PiNat.self_mem_cylinder _ _⟩

theorem traces_take {u v : Word} (b : u ∈ traces K n) (w : ∀ i < n, v i = u i) :
    v ∈ traces K n := by
  obtain ⟨x,a,l⟩ := mem_iUnion₂.mp b
  exact mem_iUnion₂.mpr ⟨x,a,fun i t => (w i t).trans (l i t)⟩

theorem traces_small {w : Word} (b : w ∈ traces K n) (u : m ≤ n) : w ∈ traces K m := by
  obtain ⟨x,a,l⟩ := mem_iUnion₂.mp b
  exact mem_iUnion₂.mpr ⟨x,a,fun i t => l i (t.trans_le u)⟩

theorem to_plan {Q : ℕ → Word} {w : Word} {φ : ℕ → ℕ} (d : IsClosed K)
    (s : StrictMono φ) (h : Tendsto Q atTop (𝓝 w)) (b : ∀ i, Q i ∈ traces K (φ i)) :
    w ∈ Subtype.val '' K := by
  apply (d.isCompact.image continuous_subtype_val).isClosed.closure_subset
  apply mem_closure_iff.mpr
  intro V o l
  obtain ⟨_,⟨u,n,rfl⟩,r,p⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).mem_nhds_iff.mp (o.mem_nhds l)
  obtain ⟨i,v,z⟩ := ((h.eventually ((PiNat.isOpen_cylinder _ _ _).mem_nhds r)).and
    (eventually_ge_atTop n)).exists
  obtain ⟨x,a,g⟩ := mem_iUnion₂.mp (traces_small (b i) (z.trans (s.id_le i)))
  exact ⟨_,p (fun j e => (g j e).symm.trans (v j e)),x,a,rfl⟩
end
end Lens

#print axioms Lens.traces_open
#print axioms Lens.traces_of
#print axioms Lens.traces_take
#print axioms Lens.traces_small
#print axioms Lens.to_plan
