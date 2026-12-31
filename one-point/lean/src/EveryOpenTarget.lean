import SpacedIntervals
import ReturnPower

/-! For the application to Question 2.12 we allow the original point
even outside the closure of the target. -/
namespace Inside.RightSide
noncomputable section
open Set Function Filter Classical
attribute [local instance] Ultrafilter.addSemigroup


universe u
variable {X : Type u} [TopologicalSpace X] [CompactSpace X] {T : X → X} {U : Set X}

theorem hits (c : Continuous T) (a : Minimal T) (x : X) (o : IsOpen U)
    (n : U.Nonempty) : ∃ t ∈ chosen, T^[t.val] x ∈ U := by
  obtain ⟨m,g,h⟩ := a x U o n
  obtain ⟨b,v⟩ := in_power a c o h (m+1) (Nat.succ_pos m)
  obtain ⟨k,w,q⟩ := for_day g (b+m+1)
  obtain ⟨t,r,s,_,z,y⟩ := v (k*k)
  refine ⟨⟨t+m,by omega⟩,⟨k,?_,?_⟩,?_⟩
  · exact ⟨show k*k ≤ t+m by omega,show t+m < k*k+k by omega⟩
  · change modulus k ∣ t+m+1
    rw [q,add_assoc]
    exact dvd_add z dvd_rfl
  change T^[t+m] x ∈ U
  rwa [iterate_add_apply]

def closed_minimal (T : X → X) :=
  ∀ F : Set X, IsClosed F → F.Nonempty → MapsTo T F F → F = univ

theorem dense_orbit (c : Continuous T) (h : closed_minimal T) : Minimal T := by
  intro x V o g
  let W := Set.range (fun j : ℕ => T^[j+1] x)
  have f : MapsTo T W W := by
    rintro _ ⟨j,rfl⟩
    exact ⟨j+1,Function.iterate_succ_apply' T _ x⟩
  have y := h (closure W) isClosed_closure
    ⟨T^[1] x,subset_closure (show T^[1] x ∈ W from ⟨0,rfl⟩)⟩ (f.closure c)
  obtain ⟨z,l⟩ := g
  have r : z ∈ closure W := by rw [y];trivial
  obtain ⟨_,b,j,rfl⟩ := mem_closure_iff.mp r V o l
  exact ⟨j+1,Nat.succ_pos _,b⟩

def veryStrong (A : Days) :=
  ∃ (E : Type u) (_ : TopologicalSpace E) (_ : CompactSpace E)
    (f : E → E) (_ : Continuous f) (_ : closed_minimal f) (x : E) (V : Set E),
      IsOpen V ∧ x ∈ closure V ∧ ∀ t : ℕ+, f^[t.val] x ∈ V → t ∈ A

theorem fails : ¬veryStrong.{u} chosenᶜ := by
  rintro ⟨E,b,y,f,c,a,x,V,o,v,k⟩
  obtain ⟨z,_,d⟩ := mem_closure_iff.mp v univ isOpen_univ trivial
  obtain ⟨t,g,h⟩ := hits c (dense_orbit c a) x o ⟨z,d⟩
  exact k t h g

theorem question_2_12 :
    ∃ A : Set ℕ+, (∀ p : Beta, p+p=p → A ∈ p) ∧
      (∃ R, minimalRight R ∧ ∀ p ∈ R, p+p=p → A ∈ p) ∧ ¬veryStrong.{u} A :=
  ⟨chosenᶜ,accepted,all_minimal_right,fails⟩

end
end Inside.RightSide

#print axioms Inside.RightSide.hits
#print axioms Inside.RightSide.dense_orbit
#print axioms Inside.RightSide.fails
#print axioms Inside.RightSide.question_2_12
