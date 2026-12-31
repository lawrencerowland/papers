import AlgebraicReturns
/-! Bounded waits are equivalent to membership somewhere in each minimal left ideal. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {T f g : X → X} {x y : X} {U K J : Set X}
variable {p q : Inside.Beta} {L R : Set Inside.Beta} {d : ℕ}
variable {V W : Set X} {a b : ℕ} {A : Dates}

theorem wait_shift (h : Often (fun n => n ∈ A)) (p : Inside.Beta) :
    ∃ i : ℕ+, positiveDates A ∈ pure i+p := by
  obtain ⟨k,v⟩ := h
  have l (t : ℕ+) : ∃ i : Fin (k+1), i.val+1+t.val ∈ A := by
    obtain ⟨n,b,c,r⟩ := v (t.val+1)
    exact ⟨⟨n-(t.val+1),by omega⟩,by change n-(t.val+1)+1+t.val ∈ A; convert r using 1;omega⟩
  choose f w using l
  obtain ⟨j,e⟩ := Inside.value p f
  refine ⟨⟨j.val+1,Nat.succ_pos _⟩,(pure_shift _ _ _).mpr ?_⟩
  exact e.mono fun t a => by
    change j.val+1+t.val ∈ A
    rw [←a]
    exact w _

theorem often_ideals :
    Often (fun n => n ∈ A) ↔ ∀ L, Inside.minimalLeft L → ∃ p ∈ L, positiveDates A ∈ p := by
  constructor
  · intro h M a
    obtain ⟨q,r⟩ := a.1.1
    obtain ⟨s,w⟩ := wait_shift h q
    exact ⟨_,a.1.2 (pure s) _ r,w⟩
  intro v
  apply (day_set_bound v).weaken
  rintro _ ⟨s,r,rfl⟩
  exact r

theorem one_left {ι : Type} (v : Inside.minimalLeft L) (D : ι → Inside.Days)
    (h : ∀ F : Finset ι, ∃ q ∈ L, ∀ i ∈ F, D i ∈ q) :
    ∃ q ∈ L, ∀ i, D i ∈ q := by
  let U (i : ι) := {p : Inside.Beta | D i ∈ p}
  have z (F : Finset ι) : (L ∩ ⋂ i ∈ F, U i).Nonempty := by
    obtain ⟨q,w,r⟩ := h F
    exact ⟨q,w,mem_iInter₂.mpr r⟩
  obtain ⟨q,w,r⟩ := (Inside.left_closed v).isCompact.inter_iInter_nonempty U
    (fun _ => ultrafilter_isClosed_basic _) z
  exact ⟨q,w,mem_iInter.mp r⟩
end
end Lens

#print axioms Lens.wait_shift
#print axioms Lens.often_ideals
#print axioms Lens.one_left
