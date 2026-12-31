import SmallCovers
/-! Each row narrows the previous closed set. Inconsistent readings leave a singleton chosen from the previous set. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open Metric
variable {X : Type} [MetricSpace X] [Nonempty X] [CompactSpace X] {n : ℕ} {x y : X}

def cutTo (S : Set X) (c : X) (n : ℕ) : Set X :=
  if (S ∩ closedBall c (unitRadius n)).Nonempty then S ∩ closedBall c (unitRadius n)
  else {epsilon (fun y => y ∈ S)}

def narrow (X : Type) [MetricSpace X] [Nonempty X] [CompactSpace X] (u : Hue) : ℕ → Set X
  | 0 => univ
  | n+1 => cutTo (narrow X u n) (whichBall X n u).val n

theorem narrowed (X : Type) [MetricSpace X] [Nonempty X] [CompactSpace X] (u : Hue) (n : ℕ) :
    IsClosed (narrow X u n) ∧ (narrow X u n).Nonempty := by
  induction n with
  | zero => exact ⟨isClosed_univ,univ_nonempty⟩
  | succ n ih =>
      rw [narrow,cutTo]
      split
      · exact ⟨ih.1.inter isClosed_ball,by assumption⟩
      · exact ⟨isClosed_singleton,singleton_nonempty _⟩

theorem smaller_step (X : Type) [MetricSpace X] [Nonempty X] [CompactSpace X]
    (u : Hue) (n : ℕ) : narrow X u (n+1) ⊆ narrow X u n := by
  rw [narrow,cutTo]
  split
  · exact inter_subset_left _ _
  · exact singleton_subset_iff.mpr (epsilon_spec (narrowed X u n).2)

theorem close_step {u : Hue} (a : x ∈ narrow X u (n+1)) (b : y ∈ narrow X u (n+1)) :
    dist x y ≤ unitRadius n + unitRadius n := by
  rw [narrow,cutTo] at a b
  split at a
  · next h =>
      rw [if_pos h] at b
      exact (dist_triangle_right _ _ _).trans (add_le_add
      (mem_closedBall.mp a.2) (mem_closedBall.mp b.2))
  · rename_i h
    rw [if_neg h] at b
    rw [show x=y from (mem_singleton_iff.mp a).trans (mem_singleton_iff.mp b).symm,dist_self]
    unfold unitRadius
    positivity

theorem stable_step (X : Type) [MetricSpace X] [Nonempty X] [CompactSpace X]
    (u : Hue) (n : ℕ) : ∀ᶠ v in 𝓝 u, narrow X v n = narrow X u n := by
  induction n with
  | zero => exact eventually_of_forall fun _ => rfl
  | succ n ih =>
      filter_upwards [ih,same_ball X n u] with v a b
      rw [narrow,narrow,a,b]

theorem retains {u : Hue} (d : ∀ n, x ∈ closedBall (whichBall X n u).val (unitRadius n))
    (n : ℕ) : x ∈ narrow X u n := by
  induction n with
  | zero => exact mem_univ _
  | succ n ih =>
      rw [narrow,cutTo,if_pos (show (_ ∩ _ : Set X).Nonempty from ⟨x,ih,d n⟩)]
      exact ⟨ih,d n⟩
end
end Lens

#print axioms Lens.narrowed
#print axioms Lens.smaller_step
#print axioms Lens.close_step
#print axioms Lens.stable_step
#print axioms Lens.retains
