import DoubleMarks
import OneObserver
/-! After bringing the start home, the second copy cannot even become equal to the first one at some later time, unless a single mark suffices. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {T f g : X → X} {x y : X} {U K J : Set X}
variable {p q : Inside.Beta} {L R : Set Inside.Beta} {d : ℕ}
variable {V W : Set X} {a b : ℕ} {A : Dates}
variable {z : X} {n : ℕ}

theorem eventually_meets (c : Continuous T) (v : meetAt T x y) (l : T^[n] y = T^[n] z) :
    meetAt T x z := by
  obtain ⟨f,b,t⟩ := v
  have a : envelope T ⊆ {g | T^[n] (g y) = T^[n] (g z)} := by
    apply closure_minimal _
      (isClosed_eq ((c.iterate n).comp (continuous_apply y))
        ((c.iterate n).comp (continuous_apply z)))
    rintro _ ⟨m,rfl⟩
    change T^[n] (T^[m] y) = T^[n] (T^[m] z)
    rw [←iterate_add_apply,←iterate_add_apply,Nat.add_comm,iterate_add_apply,iterate_add_apply,l]
  exact ⟨_,time_after c b n,(congrArg T^[n] t).trans (a b)⟩

theorem copy_cannot_meet (c : Continuous T) (m : Minimal T) (l : Inside.minimalLeft L)
    (v : p ∈ L) (e : p+p=p) (a : travel T p x = x)
    (b : K.Finite) (h : irredundant T x K) (u : y ∈ K)
    (w : T^[n] y = T^[n] (travel T p z)) : K = {y} := by
  have f : travel T p (travel T p z) = travel T p z := congrFun (travel_idem c e) z
  have q := fixed_apart c l v a f (eventually_meets c (finite_meets c b h y u) w)
  rw [←q] at w
  exact (h.2 _ (singleton_subset_iff.mpr u) (after_meeting c m w)).symm

theorem second_survives (c : Continuous T) (m : Minimal T) (l : Inside.minimalLeft L)
    (v : p ∈ L) (e : p+p=p) (a : travel T p x = x)
    (b : K.Finite) (h : irredundant T x K) (u : ∀ y, K ≠ {y}) (n : ℕ) :
    InjOn T^[n] (K ∪ travel T p '' K) := by
  have i := finite_separated c b h
  have g := i _ (time_in T n)
  rintro y (d|⟨r,j,rfl⟩) z (t|⟨s,k,rfl⟩) w
  · exact g d t w
  · exact (u _ (copy_cannot_meet c m l v e a b h d w)).elim
  · exact (u _ (copy_cannot_meet c m l v e a b h t w.symm)).elim
  exact congrArg _ (i _ (time_after c (travel_in _ p) n) j k w)
end
end Lens

#print axioms Lens.eventually_meets
#print axioms Lens.copy_cannot_meet
#print axioms Lens.second_survives
