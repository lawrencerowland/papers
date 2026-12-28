import Idempotence
open Set Function
namespace Feedback
variable {n m k l b t i j r s u v p q a d h z : ℕ}
variable {A B R E D U V : Set ℕ+}
open TopologicalSpace Topology
variable {y : Tape}

/- The same proof of the finite-interior criterion yields
   arbitrarily long stretches of bounded gaps for every dcPS set. -/
def piecewise (A : Set ℕ+) :=
  ∃ k : ℕ, ∀ l : ℕ, ∃ s : ℕ, ∀ t, s ≤ t → t < s+l →
    ∃ i ∈ A, t ≤ i.val ∧ i.val < t+k

theorem witness (h : A ∈ dcPS) :
    ∃ R, rich syndetic R ∧ R ∩ Aᶜ ∉ dcS := by
  obtain ⟨B,b,D,d,e⟩ := h
  rw [characterize] at b
  rw [recurrence_dual] at d
  obtain ⟨R,r,p⟩ := b
  refine ⟨R,p,fun q => ?_⟩
  obtain ⟨t,u,v,f⟩ := d _ q
  exact f (e.symm ▸ (show t ∈ B ∩ D from ⟨r v,u⟩))

theorem bounded_sum (f : E.Finite) : ∃ k : ℕ, ∀ e ∈ E, e.val ≤ k := by
  have z := f.image (fun e : ℕ+ => e.val)
  obtain ⟨k,v⟩ := z.bddAbove
  exact ⟨k,fun e q => v (mem_image_of_mem _ q)⟩

theorem stretches (h : A ∈ dcPS) : piecewise A := by
  classical
  obtain ⟨R,p,v⟩ := witness h
  let C := R ∩ Aᶜ
  have c : ¬ rich syndetic C := fun q => v (realisation q)
  unfold rich at c
  push_neg at c
  obtain ⟨E,f,g,r⟩ := c
  obtain ⟨k,z⟩ := bounded_sum f
  obtain ⟨b,y⟩ := p E f (fun _ d => (g d).1)
  change ¬ ∃ h : ℕ, ∀ n : ℕ, ∃ u ∈ Feedback.interior C E, n ≤ u.val ∧ u.val < n+h at r
  push_neg at r
  refine ⟨b+k,fun l => ?_⟩
  obtain ⟨s,a⟩ := r (l+b)
  refine ⟨s,fun t d e => ?_⟩
  obtain ⟨u,⟨q,m⟩,u₁,u₂⟩ := y t
  by_contra o
  push_neg at o
  refine (show ¬u ∈ Feedback.interior C E from fun w => ?_) ?_
  · have := a u w (by omega)
    omega
  refine ⟨⟨q,fun j => by have := o u j u₁; omega⟩,fun i w => ⟨m i w,fun j => ?_⟩⟩
  have l₁ := z i w
  have l₂ : (i+u).val = i.val + u.val := rfl
  have := o (i+u) j (by omega)
  omega

end Feedback

#print axioms Feedback.witness
#print axioms Feedback.bounded_sum
#print axioms Feedback.stretches
