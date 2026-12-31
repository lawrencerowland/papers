import ClosureInAnySize
/-! A direct comparison with the algebraic condition in BHS 2.9(f). -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {p q r : Inside.Beta} {L M : Set Inside.Beta} {A : Dates} {S : Inside.Days} {a b : ℕ+}

def vset (S : Inside.Days) : Dates := insert 0 ((fun t : ℕ+ => t.val) '' S)

theorem positive_in_vset (a : ℕ+) : a.val ∈ vset S ↔ a ∈ S := by
  constructor
  · rintro (h|⟨b,g,t⟩)
    · exact False.elim (a.property.ne' h)
    · rwa [← (show b = a from Subtype.ext t)]
  exact fun h => Or.inr ⟨_,h,rfl⟩

theorem pure_law (a b : ℕ+) :
    (pure (a+b) : Inside.Beta) = pure a + pure b := by
  apply Ultrafilter.ext
  intro V
  simp only [Inside.convention,Ultrafilter.mem_pure,mem_setOf_eq]

theorem pure_shift (a : ℕ+) (p : Inside.Beta) (S : Inside.Days) :
    S ∈ pure a+p ↔ {t : ℕ+ | a+t ∈ S} ∈ p := by
  rw [Inside.convention,Ultrafilter.mem_pure]
  rfl

theorem almost_shifts (e : p+p=p) (w : S ∈ p)
    (g : ∀ a ∈ S, ∀ r : Inside.Beta, pure a+p=r+p → S ∈ r) (k : ℕ) :
    {t : ℕ+ | matchAt (vset S) k t.val} ∈ p := by
  have h : ∀ i ∈ Finset.range k, ∀ᶠ (t : ℕ+) in p, i ∈ vset S → t.val+i ∈ vset S := by
    intro i _
    by_cases l : i ∈ vset S
    · rcases l with rfl|⟨a,b,rfl⟩
      · exact (eventually_of_mem w fun t u _ => (positive_in_vset t).mpr u)
      have y := g a b (pure a+p) (by rw [add_assoc,e])
      have j : {t : ℕ+ | a+t ∈ S} ∈ p :=
        (pure_shift a p S).mp y
      exact eventually_of_mem j fun t u _ => by
        rw [Nat.add_comm]
        exact (positive_in_vset (a+t)).mpr u
    · exact eventually_of_forall fun _ v => (l v).elim
  have f := (eventually_all_finite (Finset.range k).finite_toSet
    (p:=fun i (t : ℕ+) => i ∈ vset S → t.val+i ∈ vset S) (l:=(p : Filter ℕ+))).mpr h
  exact f.mono fun _ z i n => z i (Finset.mem_range.mpr n)

set_option maxHeartbeats 600000 in
theorem shifted_matches (f : r+p=p)
    (g : ∀ a ∈ S, ∀ r : Inside.Beta, pure a+p=r+p → S ∈ r)
    (u : b ∈ S) {k : ℕ} (h : matchAt (vset S) k b.val) :
    {t : ℕ+ | matchAt (vset S) k t.val} ∈ pure b+r := by
  have y : ∀ i ∈ Finset.range k, ∀ᶠ (t : ℕ+) in (pure b+r : Inside.Beta),
      i ∈ vset S → t.val+i ∈ vset S := by
    intro i l
    by_cases m : i ∈ vset S
    · rcases m with rfl|⟨a,d,rfl⟩
      · have z := g b u (pure b+r) (by rw [add_assoc,f])
        exact eventually_of_mem z fun t w _ => (positive_in_vset t).mpr w
      have v := h _ (Finset.mem_range.mp l) ((positive_in_vset a).mpr d)
      rw [Nat.add_comm] at v
      have j := g (a+b) ((positive_in_vset (a+b)).mp v) (pure a+(pure b+r)) (by
        rw [pure_law,←add_assoc,add_assoc _ r,f])
      have o : {t : ℕ+ | a+t ∈ S} ∈ pure b+r :=
        (pure_shift a (pure b+r) S).mp j
      exact eventually_of_mem o fun t w _ => by
        rw [Nat.add_comm]
        exact (positive_in_vset (a+t)).mpr w
    · exact eventually_of_forall fun _ v => (m v).elim
  have z := (eventually_all_finite (Finset.range k).finite_toSet
    (p:=fun i (t : ℕ+) => i ∈ vset S → t.val+i ∈ vset S)
    (l:=((pure b+r : Inside.Beta) : Filter ℕ+))).mpr y
  exact z.mono fun _ w i n => w i (Finset.mem_range.mpr n)
end
end Lens

#print axioms Lens.positive_in_vset
#print axioms Lens.pure_law
#print axioms Lens.pure_shift
#print axioms Lens.almost_shifts
#print axioms Lens.shifted_matches
