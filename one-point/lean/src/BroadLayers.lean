import ClockBands
/-! Choose layers wide enough to approach every lit point of the common cut along every infinite selection of layers. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {k l i j t n m a : ℕ} {x y z : Tape} {K U V : Set Tape} {A B : Bank}
variable {r : ℕ → ℕ} {I J : Dates}

theorem tape_index : ∃ b : ℕ → Set Tape, (∀ i, IsOpen (b i)) ∧
    ∀ V : Set Tape, IsOpen V → ∀ x ∈ V, ∃ i, x ∈ b i ∧ b i ⊆ V := by
  let U := countableBasis Tape
  haveI : Nonempty U := by
    obtain ⟨W,d,_⟩ := (isBasis_countableBasis Tape).mem_nhds_iff.mp
      (isOpen_univ.mem_nhds (mem_univ origin))
    exact ⟨⟨W,d⟩⟩
  obtain ⟨f,q⟩ := exists_surjective_nat (↥U)
  refine ⟨fun i => (f i).val,fun i => isOpen_of_mem_countableBasis (f i).property,fun V o x b => ?_⟩
  obtain ⟨D,j,p,t⟩ := (isBasis_countableBasis Tape).mem_nhds_iff.mp (o.mem_nhds b)
  obtain ⟨i,u⟩ := q ⟨D,j⟩
  exact ⟨i,by dsimp only;rw [u];exact ⟨p,t⟩⟩

def reachesEverywhere (r : ℕ → ℕ) :=
  ∀ I : Dates, I.Infinite → litCut ⊆ closure (layers r I)

theorem approach_cut :
    ∃ L : ℕ → ℕ → ℕ, ∀ r : ℕ → ℕ, (∀ n, L n (r n) < r (n+1)) → reachesEverywhere r := by
  obtain ⟨V,o,w⟩ := tape_index
  have e (k i : ℕ) : ∃ t : ℕ, (V i ∩ litCut).Nonempty →
      0 < t ∧ nextBit^[t] origin ∈ V i ∩ (torch ∩ cut k) := by
    by_cases p : (V i ∩ litCut).Nonempty
    · obtain ⟨x,g,l,b⟩ := p
      obtain ⟨t,q,u⟩ := tape_minimal origin _ ((o i).inter (torch_clopen.2.inter (exact_cut k).2))
        ⟨x,g,l,mem_iInter.mp b _⟩
      exact ⟨t,fun _ => ⟨q,u⟩⟩
    · exact ⟨0,fun b => (p b).elim⟩
  choose t h using e
  let L (n k : ℕ) := (Finset.range (n+1)).sup (t k)
  refine ⟨L,fun r a I u x b => ?_⟩
  apply mem_closure_iff.mpr
  intro U d f
  obtain ⟨i,j,l⟩ := w _ d _ f
  obtain ⟨n,v,g⟩ := u.exists_gt i
  obtain ⟨p,m,z,y⟩ := h (r n) i ⟨x,j,b⟩
  have s : t (r n) i ≤ L n (r n) :=
    Finset.le_sup (f:=t (r n)) (Finset.mem_range.mpr (by omega))
  have q : origin ∈ alignedStarts := board_aligned ⟨allGraph,rfl⟩
  exact ⟨_,l m,mem_iUnion₂.mpr ⟨n,v,z,y,fun c =>
    Nat.not_dvd_of_pos_of_lt p ((s.trans_lt (a n)).trans (clock_chain_law.1 _))
      ((read_cut q _ _).mp c)⟩⟩

theorem outer_bound (e : r 0 = 0) (g : StrictMono r) (I : Dates) :
    closure (layers r I) ⊆ layers r I ∪ litCut := by
  intro x b
  have u : x ∈ torch := closure_minimal
    (show layers r I ⊆ torch from fun _ a => (all_outside r I a).1) torch_clopen.1 b
  by_cases v : x ∈ alignedStarts
  · exact Or.inr ⟨u,v⟩
  have a : x ∈ layers r univ := by rw [all_layers e g];exact ⟨u,v⟩
  obtain ⟨n,_,m⟩ := mem_iUnion₂.mp a
  by_cases p : n ∈ I
  · exact Or.inl (mem_iUnion₂.mpr ⟨n,p,m⟩)
  have j : Disjoint I {n} := Set.disjoint_singleton_right.mpr p
  exact ((Set.disjoint_left.mp ((separate_layers g j).closure_left (layers_open _ _)))
    b (mem_iUnion₂.mpr ⟨n,mem_singleton _,m⟩)).elim

theorem layer_closure (e : r 0 = 0) (g : StrictMono r)
    (a : reachesEverywhere r) (w : I.Infinite) :
    closure (layers r I) = layers r I ∪ litCut :=
  Subset.antisymm (outer_bound e g _) (union_subset subset_closure (a I w))

theorem regular_layers (e : r 0 = 0) (g : StrictMono r)
    (a : reachesEverywhere r) (w : Iᶜ.Infinite) :
    interior (closure (layers r I)) = layers r I := by
  refine Subset.antisymm ?_ (interior_maximal subset_closure (layers_open _ _))
  intro x b
  rcases outer_bound e g I (interior_subset b) with h|h
  · exact h
  have m : Disjoint (layers r I) (layers r Iᶜ) := separate_layers g disjoint_compl_right
  have u : Disjoint (interior (closure (layers r I))) (layers r Iᶜ) :=
    (m.closure_left (layers_open _ _)).mono_left interior_subset
  exact (Set.disjoint_left.mp (u.closure_right isOpen_interior) b (a _ w h)).elim

end
end Lens

#print axioms Lens.tape_index
#print axioms Lens.approach_cut
#print axioms Lens.outer_bound
#print axioms Lens.layer_closure
#print axioms Lens.regular_layers
