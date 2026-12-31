import RecordedPairs
/-! Any simultaneous clopen resolution with no extra distinctions has proximal fibres. In a minimal system each clopen representative is unique. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}
variable [CompactSpace X] [T2Space X]
variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {S : Y → Y}
variable {f : X → Y} {L D : Set Y}
open Chorus
variable {ι : Type} {D₀ : ι → Set Y} {U₀ : ι → Set X}

def separatesFibre (T : X → X) (f : X → Y) (U₀ : ι → Set X) :=
  ∀ x y, f x = f y → (∀ i (n : ℕ), T^[n] x ∈ U₀ i ↔ T^[n] y ∈ U₀ i) → x = y

theorem generated_proximal (c : Continuous T) (s : Continuous S) (m : Minimal S)
    (a : Continuous f) (w : Semiconj f T S) (o : ∀ i, IsOpen (D₀ i))
    (h : ∀ i, resolvesOpen f (D₀ i) (U₀ i)) (b : separatesFibre T f U₀) :
    proximalFibres T f := by
  obtain ⟨I,d,l⟩ := smallest_piece c
  obtain ⟨p,k⟩ := d.2.2.1
  intro x y e
  have v := same_under_limit a w (d.1 k) e
  refine ⟨_,d.1 k,b _ _ v ?_⟩
  intro i n
  exact ⟨bit_matches c s m w (o i) (h i) v
    (fun V => frequent_pair c d l k (V:=V)) n,
    bit_matches c s m w (o i) (h i) v.symm
    (fun V => frequent_pair c d l k (V:=V)) n⟩

theorem represented_inclusion (c : Continuous T) (r : Minimal T)
    (s : Continuous S) (m : Minimal S) (w : Semiconj f T S)
    (o : IsOpen D) (h : resolvesOpen f L U) (b : resolvesOpen f D V)
    (e : closure L ⊆ closure D) : U ⊆ V := by
  intro y g
  by_contra j
  apply frontier_scarce s m o (f y)
  apply often_ps
  apply (bounded r c y (h.1.2.inter b.1.1.isOpen_compl) ⟨y,g,j⟩).weaken
  rintro t ⟨q,d,k⟩
  refine ⟨q,?_⟩
  rw [o.frontier_eq,← w.iterate_right]
  exact ⟨e (h.2.2 d),fun z => k (b.2.1 z)⟩

theorem projection_inclusion (v : Surjective f)
    (h : resolvesOpen f L U) (b : resolvesOpen f D V) (e : U ⊆ V) :
    closure L ⊆ closure D := by
  apply closure_minimal _ isClosed_closure
  intro y r
  obtain ⟨z,rfl⟩ := v y
  exact b.2.2 (e (h.2.1 r))

theorem same_clopen (c : Continuous T) (r : Minimal T) (s : Continuous S) (m : Minimal S)
    (v : Surjective f) (w : Semiconj f T S) (p : IsOpen L) (o : IsOpen D)
    (h : resolvesOpen f L U) (b : resolvesOpen f D V) :
    U = V ↔ closure L = closure D :=
  ⟨fun e => Subset.antisymm (projection_inclusion v h b e.subset)
      (projection_inclusion v b h e.symm.subset),
    fun e => Subset.antisymm (represented_inclusion c r s m w o h b e.subset)
      (represented_inclusion c r s m w p b h e.symm.subset)⟩
end
end Lens

#print axioms Lens.generated_proximal
#print axioms Lens.represented_inclusion
#print axioms Lens.projection_inclusion
#print axioms Lens.same_clopen
