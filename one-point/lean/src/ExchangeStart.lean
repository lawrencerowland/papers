import ClosureReadout
/-! A single successful mark permits the two starting points to be interchanged in any compact comparison. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}
variable [CompactSpace X] [T2Space X]

theorem common_moves (c : Continuous T) (a : Chorus.carries T x {y})
    (h : Chorus.carries T x K) (o : IsOpen V) (g : K ⊆ V) :
    Often (fun t => t ∈ Chorus.move T x K V ∧ T^[t] y ∈ V) := by
  obtain ⟨U,b,s,w⟩ := normal_exists_closure_subset h.1 o g
  obtain ⟨d,l⟩ := h.2.2 U b s
  let F (i : ℕ) := if T^[i] y ∈ V then T^[i] ⁻¹' V else T^[i] ⁻¹' (closure U)ᶜ
  let W := ⋂ i ∈ Finset.range (d+1), F i
  have p : IsOpen W := by
    apply isOpen_biInter_finset
    intro i _
    dsimp only [F]
    split
    · exact o.preimage (c.iterate i)
    · exact isClosed_closure.isOpen_compl.preimage (c.iterate i)
  have j : y ∈ W := by
    apply mem_iInter₂.mpr
    intro i _
    by_cases r : T^[i] y ∈ V
    · rw [show F i = T^[i] ⁻¹' V from if_pos r]
      exact r
    · rw [show F i = T^[i] ⁻¹' (closure U)ᶜ from if_neg r]
      exact fun u => r (w u)
  obtain ⟨k,q⟩ := a.2.2 _ p (singleton_subset_iff.mpr j)
  refine ⟨k+d,fun n => ?_⟩
  obtain ⟨t,r,e,_,f,u⟩ := q n
  obtain ⟨v,h₁,h₂,y₁,y₂,z⟩ := l t
  refine ⟨v,by omega,by omega,⟨y₁,w (subset_closure y₂),fun _ i => w (subset_closure (z _ i))⟩,?_⟩
  have hh : v-t ∈ Finset.range (d+1) := Finset.mem_range.mpr (by omega)
  have p₁ := mem_iInter₂.mp f _ hh
  have p₂ := mem_iInter₂.mp (u y (mem_singleton _)) _ hh
  by_cases i : T^[v-t] y ∈ V
  · rw [show v = v-t+t from (Nat.sub_add_cancel h₁).symm,iterate_add_apply]
    simpa only [F,if_pos i,mem_preimage] using p₂
  · have q₁ : T^[v-t] (T^[t] x) ∉ closure U := by
      simpa only [F,if_neg i,mem_preimage,mem_compl_iff] using p₁
    rw [← iterate_add_apply,Nat.sub_add_cancel h₁] at q₁
    exact (q₁ (subset_closure y₂)).elim

theorem exchange_start (c : Continuous T) (a : Chorus.carries T x {y})
    (h : Chorus.carries T x K) : Chorus.carries T y K := by
  refine ⟨h.1,h.2.1,fun V o g => (common_moves c a h o g).weaken ?_⟩
  exact fun _ b => ⟨b.1.1,b.2,b.1.2.2⟩

theorem reverse_start (c : Continuous T) (m : Minimal T) (a : Chorus.carries T x {y}) :
    Chorus.carries T y {x} := exchange_start c a (carries_self c m x)

theorem identical_plans (c : Continuous T) (m : Minimal T) :
    Chorus.carries T x {y} ↔ ∀ K, Chorus.carries T x K ↔ Chorus.carries T y K :=
  ⟨fun a _ => ⟨exchange_start c a,exchange_start c (reverse_start c m a)⟩,
    fun h => (h _).mpr (carries_self c m y)⟩
end
end Lens

#print axioms Lens.common_moves
#print axioms Lens.exchange_start
#print axioms Lens.reverse_start
#print axioms Lens.identical_plans
