import SmallImages
/-! An infinite minimal plan contains an infinite pairwise distal subset. A single finite pointwise image forces a finite working subplan. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}
variable [CompactSpace X] [T2Space X]
variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {S : Y → Y}
variable {f : X → Y} {L D : Set Y}

theorem shrink_if_finite (c : Continuous T) (h : Chorus.carries T x K)
    (v : p ∈ envelope T) (a : (p '' K).Finite) :
    ∃ J ⊆ K, J.Finite ∧ Chorus.carries T x J := by
  obtain ⟨q,b,e⟩ := exact_land c h v
  have t : ((q ∘ p) '' K).Finite := by rw [image_comp];exact a.image _
  exact ⟨_,image_subset_iff.mpr e.2,t,finite_project c h (composed c b v) e.2 t⟩

theorem minimal_finite_image (c : Continuous T) (h : irredundant T x K)
    (v : p ∈ envelope T) : (p '' K).Finite ↔ K.Finite := by
  refine ⟨fun a => ?_,fun a => a.image _⟩
  obtain ⟨J,b,d,e⟩ := shrink_if_finite c h.1 v a
  rwa [← h.2 J b e]

theorem many_distal (c : Continuous T) (h : irredundant T x K) (e : K.Infinite) :
    ∃ J ⊆ K, J.Infinite ∧ separateOn T J := by
  obtain ⟨p,b,_,l,d⟩ := distal_projection c h.1
  exact ⟨_,image_subset_iff.mpr l.2,fun v => e ((minimal_finite_image c h b).mp v),
    fun _ s => (d _ s).mono (image_subset_range _ _)⟩

def proximalFibres (T : X → X) (f : X → Y) :=
  ∀ y z, f y = f z → meetAt T y z

theorem inject_distal (b : proximalFibres T f) (a : separateOn T K) : InjOn f K := by
  intro y u z v e
  obtain ⟨p,h,l⟩ := b y z e
  exact a p h u v l

theorem proximal_prices (c : Continuous T) (h : irredundant T x K) (b : proximalFibres T f) :
    (f '' K).Finite ↔ K.Finite := by
  refine ⟨fun g => ?_,fun d => d.image _⟩
  by_contra w
  obtain ⟨J,a,e,d⟩ := many_distal c h w
  exact e ((g.subset (image_mono a)).of_finite_image (inject_distal b d))

theorem finite_marks_survive (c : Continuous T) (h : irredundant T x K)
    (b : proximalFibres T f) (a : (f '' K).Finite) : InjOn f K :=
  inject_distal b (finite_separated c ((proximal_prices c h b).mp a) h)
end
end Lens

#print axioms Lens.shrink_if_finite
#print axioms Lens.minimal_finite_image
#print axioms Lens.many_distal
#print axioms Lens.inject_distal
#print axioms Lens.proximal_prices
#print axioms Lens.finite_marks_survive
