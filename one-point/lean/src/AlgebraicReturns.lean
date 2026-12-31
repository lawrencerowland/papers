import AllFiniteShifts
import FixEachStart
/-! Every finite positive pattern is present in some ultrafilter of each minimal left ideal. The algebraic test is equivalent to containing a return set. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {p q r : Inside.Beta} {L M : Set Inside.Beta} {A : Dates} {S : Inside.Days} {a b : ℕ+}

theorem day_set_bound (h : ∀ L, Inside.minimalLeft L → ∃ p ∈ L, S ∈ p) :
    Often (fun t => ∃ a ∈ S, a.val = t) := by
  by_contra v
  unfold Often at v
  push_neg at v
  have w : Inside.intervals Sᶜ := by
    intro k n
    obtain ⟨i,z⟩ := v (n+1+k)
    exact ⟨n+1+i,by omega,fun t a b g => z t.val (by omega) (by omega) ⟨t,g,rfl⟩⟩
  obtain ⟨M,l,r⟩ := Inside.along_one (Inside.intervals_iff.mp w)
  obtain ⟨p,b,d⟩ := h _ l
  obtain ⟨_,t,g⟩ := Filter.nonempty_of_mem (inter_mem d (r _ b))
  exact g t

theorem via_f_positive (h : Inside.minimalLeft L) (v : p ∈ L) (e : p+p=p) (w : S ∈ p)
    (g : ∀ a ∈ S, ∀ r : Inside.Beta, pure a+p=r+p → S ∈ r) : positive (vset S) := by
  intro k
  obtain ⟨b,u,m⟩ := Filter.nonempty_of_mem (inter_mem w (almost_shifts e w g k))
  have d : ∀ M, Inside.minimalLeft M → ∃ q ∈ M, {t : ℕ+ | matchAt (vset S) k t.val} ∈ q := by
    intro M a
    obtain ⟨r,l,_,f⟩ := Inside.RightSide.fix_right h v a
    exact ⟨_,a.1.2 (pure b) _ l,shifted_matches f g u m⟩
  apply (day_set_bound d).weaken
  rintro _ ⟨a,z,rfl⟩
  exact z

theorem algebraic_equiv (A : Dates) :
    Inside.RightSide.via_f (positiveDates A) ↔ A ∈ central := by
  refine ⟨?_,via_f_of_return⟩
  rintro ⟨S,u,L,h,p,v,e,w,g⟩
  apply seed_central (via_f_positive h v e w g) (mem_insert _ _)
  rintro t (rfl|⟨a,b,rfl⟩) l
  · exact (lt_irrefl _ l).elim
  exact u b
end
end Lens

#print axioms Lens.day_set_bound
#print axioms Lens.via_f_positive
#print axioms Lens.algebraic_equiv
