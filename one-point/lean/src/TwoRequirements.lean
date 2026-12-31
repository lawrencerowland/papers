import UpperReturns
import EveryView
import ApproachingMarks
/-! For any closed plan the test splits into an intrinsic return property of the plan and a relative approximation property of the start. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {T f g : X → X} {x y : X} {U K J : Set X}
variable {p q : Inside.Beta} {L R : Set Inside.Beta} {d : ℕ}
variable {V W : Set X} {a b : ℕ} {A : Dates}

theorem upper_of_carries (h : Chorus.carries T x K) : recursAbove T K :=
  fun V o b => (h.2.2 V o b).weaken fun _ a => ⟨a.1,fun _ j => a.2.2 _ j⟩

theorem two_requirements (c : Continuous T) :
    Chorus.carries T x K ↔ IsClosed K ∧ recursAbove T K ∧ escorts T x K := by
  refine ⟨fun h => ⟨h.1,upper_of_carries h,carries_escorts c h⟩,?_⟩
  rintro ⟨w,r,h⟩
  obtain ⟨y,l,_⟩ := h _ (time_in _ 0)
  refine ⟨w,⟨y,l⟩,fun V o a => ?_⟩
  apply (often_ideals (A:=Chorus.move T x K V)).mpr
  intro M v
  obtain ⟨p,b,u⟩ := above_ideals.mp r M v
  obtain ⟨z,d,g⟩ := escorts_left c h v
  have e : travel T p x ∈ V := by rw [g _ b]; exact a (above_point w u d)
  have t := hit_open o e
  exact ⟨p,b,Filter.mem_of_superset (inter_mem t (u _ o a))
    fun n j => ⟨n.property,j.1.2,fun _ l => j.2 l⟩⟩

theorem approximate_subplan (c : Continuous T) (h : Chorus.carries T x K)
    (w : IsClosed J) (u : J ⊆ K)
    (b : ∀ V, IsOpen V → J ⊆ V → ∃ n : ℕ, MapsTo T^[n] K V) :
    Chorus.carries T x J := by
  have d (V) (o : IsOpen V) (a : J ⊆ V) : Often (fun t => t ∈ Chorus.move T x J V) := by
    obtain ⟨n,g⟩ := b _ o a
    exact (shift_move c h o g).weaken fun _ j => ⟨j.1,j.2.1,fun _ l => j.2.2 _ (u l)⟩
  refine ⟨w,?_,d⟩
  by_contra v
  obtain ⟨t,_,_,l,_⟩ := (d ∅ isOpen_empty (fun y g => (v ⟨y,g⟩).elim)).late 0
  exact l

theorem required_hit (c : Continuous T) (h : irredundant T x K)
    (o : IsOpen W) (b : (K ∩ W).Nonempty) :
    ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ n : ℕ, MapsTo T^[n] K V → ((T^[n] '' K) ∩ W).Nonempty := by
  by_contra! w
  have e : K ∩ Wᶜ = K := by
    apply h.2 _ (inter_subset_left _ _)
    apply approximate_subplan c h.1 (h.1.1.inter o.isClosed_compl) (inter_subset_left _ _)
    intro V l j
    have z : K ⊆ V ∪ W := fun y g => or_iff_not_imp_right.mpr fun m => j ⟨g,m⟩
    obtain ⟨t,d,r⟩ := w _ (l.union o) z
    exact ⟨t,fun y g => (d g).resolve_right (fun u => (not_nonempty_iff_eq_empty.mpr r) ⟨_,mem_image_of_mem _ g,u⟩)⟩
  obtain ⟨y,l,r⟩ := b
  exact (show y ∈ K ∩ Wᶜ from e.symm ▸ l).2 r
end
end Lens

#print axioms Lens.upper_of_carries
#print axioms Lens.two_requirements
#print axioms Lens.approximate_subplan
#print axioms Lens.required_hit
