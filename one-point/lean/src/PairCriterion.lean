import FiniteLanding
/-! In any compact Hausdorff system a finite successful plan is inclusion-minimal exactly when its points are pairwise distal and each is proximal to the start. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}
variable [CompactSpace X] [T2Space X]

theorem fixed_marks (c : Continuous T) (f : K.Finite) (h : irredundant T x K)
    (s : p ∈ envelope T) (w : MapsTo p K K) (a : p ∘ p = p) :
    ∀ y ∈ K, p y = y := by
  have e := h.2 _ (image_subset_iff.mpr w) (finite_project c h.1 s w (f.image _))
  intro y d
  rw [← e] at d
  obtain ⟨z,_,rfl⟩ := d
  exact congrFun a z

theorem finite_separated (c : Continuous T) (f : K.Finite) (h : irredundant T x K) :
    separateOn T K := by
  intro p s y a z b w
  obtain ⟨q,d,l,e⟩ := landing_idem c h.1 s
  have u := fixed_marks c f h (composed c d s) l.2 e
  exact (u y a).symm.trans ((congrArg q w).trans (u z b))

theorem finite_meets (c : Continuous T) (f : K.Finite) (h : irredundant T x K) :
    ∀ y ∈ K, meetAt T x y := by
  let J := K ∩ {y | meetAt T x y}
  have g : J ⊆ K := inter_subset_left _ _
  have l : Chorus.carries T x J := by
    apply (finite_landing c (f.subset g)).mpr
    intro p s
    obtain ⟨q,d,r,e⟩ := landing_idem c h.1 s
    have u := fixed_marks c f h (composed c d s) r.2 e
    refine ⟨q,d,⟨r.1,_,composed c d s,(congrFun e x).symm⟩,?_⟩
    intro z a
    rwa [u z (g a)]
  have d := h.2 J g l
  intro y b
  exact (show y ∈ J from d.symm ▸ b).2

theorem finite_pair_test (c : Continuous T) (f : K.Finite) (w : Chorus.carries T x K) :
    irredundant T x K ↔ (∀ y ∈ K, meetAt T x y) ∧ separateOn T K :=
  ⟨fun h => ⟨finite_meets c f h,finite_separated c f h⟩,
    fun h => essential_by_pairs c w h.1 h.2⟩
end
end Lens

#print axioms Lens.fixed_marks
#print axioms Lens.finite_separated
#print axioms Lens.finite_meets
#print axioms Lens.finite_pair_test
