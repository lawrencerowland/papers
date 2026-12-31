import ExchangeStart
/-! For open questions the same interchange preserves every selected test, including all cuts in time. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}
variable [CompactSpace X] [T2Space X]

theorem quiet_not_ps {A : Dates}
    (h : ∀ d, Often (fun t => ∀ i ≤ d, t+i ∉ A)) : ¬PS A := by
  rintro ⟨d,r⟩
  obtain ⟨s,l⟩ := h d
  obtain ⟨b,_,e⟩ := r 0 s
  obtain ⟨t,p,v,a⟩ := l b
  obtain ⟨u,g,q,w⟩ := e t p v
  exact a (u-t) (by omega) (by rw [Nat.add_sub_of_le q];exact g)

theorem frontier_free (o : IsOpen U) : Dense (frontier U)ᶜ := by
  rw [o.frontier_eq]
  apply dense_iff_inter_open.mpr
  intro W b a
  obtain ⟨y,g⟩ := a
  by_cases v : y ∈ closure U
  · obtain ⟨z,u,e⟩ := mem_closure_iff.mp v W b g
    exact ⟨z,u,fun k => k.2 e⟩
  exact ⟨y,g,fun k => v k.1⟩

theorem locally_same (c : Continuous T) (m : Minimal T) (o : IsOpen U) (y : X)
    (d : ℕ) : ∃ r : ℕ, ∃ V, IsOpen V ∧ y ∈ V ∧
    ∀ x ∈ V, ∀ z ∈ V, ∀ i ≤ d, T^[r+i] x ∈ U ↔ T^[r+i] z ∈ U := by
  obtain ⟨E,e,q,h⟩ := free_interval c m isClosed_frontier.isOpen_compl (frontier_free o) d
  obtain ⟨w,_,v⟩ := dense_iff_inter_open.mp q _ isOpen_univ ⟨y,mem_univ _⟩
  obtain ⟨r,_,p⟩ := m y E e ⟨w,v⟩
  let F (i : ℕ) := if T^[r+i] y ∈ U then U else (closure U)ᶜ
  let V := ⋂ i ∈ Finset.range (d+1), T^[r+i] ⁻¹' F i
  have b : IsOpen V := by
    apply isOpen_biInter_finset
    intro i _
    apply IsOpen.preimage (c.iterate _)
    dsimp only [F]
    split
    · exact o
    · exact isClosed_closure.isOpen_compl
  refine ⟨r,V,b,?_,?_⟩
  · apply mem_iInter₂.mpr
    intro i a
    have l := h _ p i (by have := Finset.mem_range.mp a;omega)
    rw [← iterate_add_apply,Nat.add_comm,o.frontier_eq] at l
    change T^[r+i] y ∈ F i
    by_cases s : T^[r+i] y ∈ U
    · simpa only [F,if_pos s] using s
    · simp only [F,if_neg s,mem_compl_iff]
      exact fun k => l ⟨k,s⟩
  · intro x a z l i j
    have u : i ∈ Finset.range (d+1) := Finset.mem_range.mpr (by omega)
    have f : T^[r+i] x ∈ F i := mem_iInter₂.mp a i u
    have g : T^[r+i] z ∈ F i := mem_iInter₂.mp l i u
    by_cases s : T^[r+i] y ∈ U
    · simp only [F,if_pos s] at f g
      exact iff_of_true f g
    · simp only [F,if_neg s,mem_compl_iff] at f g
      exact iff_of_false (fun v => f (subset_closure v)) (fun v => g (subset_closure v))

theorem rare_mismatch (c : Continuous T) (m : Minimal T) (o : IsOpen U)
    (h : Chorus.carries T x {y}) :
    ¬ PS {t | ¬ (T^[t] x ∈ U ↔ T^[t] y ∈ U)} := by
  apply quiet_not_ps
  intro d
  obtain ⟨r,V,b,g,l⟩ := locally_same c m o y d
  obtain ⟨k,a⟩ := h.2.2 _ b (singleton_subset_iff.mpr g)
  refine ⟨k+r,fun n => ?_⟩
  obtain ⟨t,v,u,_,s,f⟩ := a n
  refine ⟨t+r,by omega,by omega,fun i e p => p ?_⟩
  rw [Nat.add_assoc,Nat.add_comm t,iterate_add_apply T (r+i) t x,iterate_add_apply T (r+i) t y]
  exact l _ s _ (f y (mem_singleton _)) i e

theorem same_selected (c : Continuous T) (m : Minimal T) (o : IsOpen U)
    (h : Chorus.carries T x {y}) (A : Dates) :
    observes T x U A ↔ observes T y U A := by
  apply insensitive (rare_mismatch c m o h)
  intro t e
  exact and_congr_left' (and_congr_right' (not_not.mp e))
end
end Lens

#print axioms Lens.quiet_not_ps
#print axioms Lens.frontier_free
#print axioms Lens.locally_same
#print axioms Lens.rare_mismatch
#print axioms Lens.same_selected
