import EveryRank
/-! For a comparison set returning at every sufficiently high rank, membership of the diary in the central family survives every infinite choice of bands. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {k l i j t n m a : ℕ} {x y z : Tape} {K U V : Set Tape} {A B : Bank}
variable {r : ℕ → ℕ} {I J : Dates}

theorem rank_copies (h : everyRank x K) (o : IsOpen U) (u : K ⊆ U) (L : ℕ) :
    ∃ N, ∀ k ≥ N, Often (fun t => inBand clockSize k t ∧
      matchAt (insert 0 (Chorus.move nextBit x K U)) L t ∧ t ∈ Chorus.move nextBit x K U) := by
  let I := (Finset.range L).filter (fun i => i ∈ Chorus.move nextBit x K U)
  let V := U ∩ ⋂ i ∈ I, nextBit^[i] ⁻¹' U
  have a : IsOpen V := o.inter (isOpen_biInter_finset fun i _ => o.preimage (continuous_next.iterate i))
  have s : K ⊆ V := fun y g => ⟨u g,mem_iInter₂.mpr fun i b =>
    (Finset.mem_filter.mp b).2.2.2 y g⟩
  obtain ⟨N,e⟩ := h.2.2 _ a s
  refine ⟨N,fun k b => (e k b).weaken ?_⟩
  rintro t ⟨l,p,f,m⟩
  have q : t ∈ Chorus.move nextBit x K U := ⟨p,f.1,fun _ j => (m _ j).1⟩
  refine ⟨l,?_,q⟩
  rintro i r (rfl|v)
  · exact Or.inr q
  have g : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr r,v⟩
  right
  rw [Nat.add_comm]
  exact ⟨by omega,by rw [iterate_add_apply];exact mem_iInter₂.mp f.2 i g,
    fun _ z => by rw [iterate_add_apply];exact mem_iInter₂.mp (m _ z).2 i g⟩

theorem band_positive (h : everyRank x K) (o : IsOpen U) (u : K ⊆ U)
    (g : StrictMono r) (w : I.Infinite) :
    positive (insert 0 (Chorus.move nextBit x K U ∩ allot (clockSize ∘ r) I)) := by
  intro L
  obtain ⟨N,e⟩ := rank_copies h o u L
  obtain ⟨n,c,v⟩ := w.exists_gt (L+N)
  have y := g.id_le n
  apply (e (r n) (by omega)).weaken
  rintro t ⟨p,a,q⟩ i d (rfl|j)
  · exact Or.inr ⟨q,n,c,p.1,fun z => p.2 (dvd_trans (clock_chain (g (Nat.lt_succ_self n))) z)⟩
  · have b := band_shift (subchain clock_chain_law g) (n:=n) p.1 j.1.1 (by omega : i ≤ n) j.2
    exact Or.inr ⟨(a i d (Or.inr j.1)).resolve_left (Nat.add_pos_left (band_pos p) i).ne',b⟩

theorem band_success (b : x ∈ alignedStarts) (h : everyRank x K) (o : IsOpen U)
    (u : K ⊆ U) (l : U ⊆ torch) (g : StrictMono r) (w : I.Infinite) :
    Diary nextBit x (layers r I ∩ U) ∈ central := by
  refine seed_central (band_positive h o u g w) (mem_insert _ _) ?_
  intro t e p
  obtain ⟨a,q⟩ := (mem_insert_iff.mp e).resolve_left p.ne'
  have y : t ∈ Diary nextBit x (layers r I) := by
    rw [across_layers b]
    exact ⟨⟨p,l a.2.1⟩,q⟩
  exact ⟨p,y.2,a.2.1⟩

theorem full_rank_section :
    ∃ s z, ∀ A, everyRank (beginTape A) (range (litTape allGraph s z)) := by
  have h : HasClique (allGraph 0) :=
    ⟨univ,fun n => ⟨n,mem_univ _,le_rfl⟩,fun _ _ _ _ _ => rfl⟩
  obtain ⟨s,b⟩ := code_exists h
  refine ⟨s,0,fun A => ?_⟩
  have e := rank_palette (B:=A) (U:=univ) (Or.inr rfl) b (mem_univ (0:Hue))
    isCompact_univ (fun k => ⟨0,fun l _ => ⟨_,mem_univ _,rfl⟩⟩)
  rwa [image_univ] at e

end
end Lens

#print axioms Lens.rank_copies
#print axioms Lens.band_positive
#print axioms Lens.band_success
#print axioms Lens.full_rank_section
