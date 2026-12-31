import MatchingPrices
/-! Projection and lifting of actual finite inclusion-minimal carriers for proximal extensions. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}
variable [CompactSpace X] [T2Space X]
variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {S : Y → Y}
variable {f : X → Y} {L D : Set Y}

theorem reflect_meeting
    (c : Continuous f) (w : Semiconj f T S)
    (b : proximalFibres T f) (r : Continuous T) :
    meetAt T x y ↔ meetAt S (f x) (f y) := by
  let g := fun p : X → X => (f (p x),f (p y))
  let h := fun q : Y → Y => (q (f x),q (f y))
  have d : Continuous g := (c.comp (continuous_apply _)).prod_mk (c.comp (continuous_apply _))
  have e : Continuous h := (continuous_apply _).prod_mk (continuous_apply _)
  have l (n : ℕ) : g (T^[n]) = h (S^[n]) :=
    Prod.ext (w.iterate_right n x) (w.iterate_right n y)
  constructor
  · rintro ⟨p,a,z⟩
    obtain ⟨q,v,e'⟩ := pair_image d e l a
    exact ⟨q,v,(congrArg Prod.fst e').trans
      ((congrArg f z).trans (congrArg Prod.snd e').symm)⟩
  · rintro ⟨q,a,z⟩
    obtain ⟨p,v,f⟩ := pair_image e d (fun n => (l n).symm) a
    obtain ⟨u,d',k⟩ := b (p x) (p y) ((congrArg Prod.fst f).trans
      (z.trans (congrArg Prod.snd f).symm))
    exact ⟨_,composed r d' v,k⟩

theorem distal_image (c : Continuous T) (a : Continuous f) (w : Semiconj f T S)
    (b : proximalFibres T f) (d : separateOn T K) : separateOn S (f '' K) := by
  rintro p h _ ⟨y,e,rfl⟩ _ ⟨z,k,rfl⟩ v
  obtain ⟨q,s,l⟩ := (reflect_meeting a w b c).mpr ⟨p,h,v⟩
  exact congrArg f (d _ s e k l)

theorem finite_down (c : Continuous T) (s : Continuous S) (a : Continuous f)
    (w : Semiconj f T S) (b : proximalFibres T f) (h : irredundant T x K)
    (e : (f '' K).Finite) : irredundant S (f x) (f '' K) ∧ InjOn f K := by
  have u := (proximal_prices c h b).mp e
  refine ⟨(finite_pair_test s e (Chorus.down a w h.1)).mpr
    ⟨?_,distal_image c a w b (finite_separated c u h)⟩,finite_marks_survive c h b e⟩
  rintro _ ⟨y,d,rfl⟩
  exact (reflect_meeting a w b c).mp (finite_meets c u h y d)

theorem finite_models (c : Continuous T) (s : Continuous S) (a : Continuous f)
    (v : Surjective f) (w : Semiconj f T S) (b : proximalFibres T f) (e : L.Finite) :
    irredundant S (f x) L ↔ ∃ K, irredundant T x K ∧ BijOn f K L := by
  refine ⟨finite_lift c a v w b e,?_⟩
  rintro ⟨K,h,q⟩
  have l : f '' K = L := Subset.antisymm (image_subset_iff.mpr q.1) q.2.2
  rw [← l]
  exact (finite_down c s a w b h (e.subset l.subset)).1
end
end Lens

#print axioms Lens.reflect_meeting
#print axioms Lens.distal_image
#print axioms Lens.finite_down
#print axioms Lens.finite_models
