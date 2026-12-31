import MinimalImages
import DiaryLimits
import DistinctDials
/-! Visits to a closed nowhere dense set cannot be piecewise syndetic. The same argument gives an ordered dichotomy for arbitrary open targets. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}
variable [CompactSpace X] [T2Space X]

theorem misses_long (c : Continuous T) (m : Minimal T) (o : IsClosed V)
    (d : Dense Vᶜ) (x : X) : ¬ PS (Diary T x V) := by
  rintro ⟨h,r⟩
  obtain ⟨W,w,l,a⟩ := free_interval c m o.isOpen_compl d h
  obtain ⟨y,_,b⟩ := dense_iff_inter_open.mp l _ isOpen_univ ⟨x,mem_univ x⟩
  obtain ⟨k,g⟩ := bounded m c x w ⟨y,b⟩
  obtain ⟨b,_,s⟩ := r 0 k
  obtain ⟨t,h₁,h₂,_,q⟩ := g b
  obtain ⟨u,⟨_,j⟩,b₁,b₂⟩ := s t h₁ h₂
  have e := a _ q (u-t) (by omega)
  rw [← iterate_add_apply,Nat.sub_add_cancel b₁] at e
  exact e j

theorem frontier_scarce (c : Continuous T) (m : Minimal T) (o : IsOpen V) (x : X) :
    ¬PS (Diary T x (frontier V)) := by
  apply misses_long c m isClosed_frontier
  rw [o.frontier_eq]
  apply dense_iff_inter_open.mpr
  intro W b a
  obtain ⟨y,g⟩ := a
  by_cases v : y ∈ closure V
  · obtain ⟨z,u,e⟩ := mem_closure_iff.mp v W b g
    exact ⟨z,u,fun k => k.2 e⟩
  exact ⟨y,g,fun k => v k.1⟩

theorem thin_difference (c : Continuous T) (m : Minimal T) (o : IsOpen V)
    (h : U ⊆ closure V) (x : X) : ¬PS (Diary T x U \ Diary T x V) := by
  intro p
  apply frontier_scarce c m o x
  refine p.up fun t b => ⟨b.1.1,?_⟩
  rw [o.frontier_eq]
  exact ⟨h b.1.2,fun j => b.2 ⟨b.1.1,j⟩⟩

theorem thick_difference (c : Continuous T) (m : Minimal T) (o : IsOpen U)
    (h : ¬ U ⊆ closure V) (x : X) : Often (fun t => t ∈ Diary T x U \ Diary T x V) := by
  obtain ⟨y,g,e⟩ := not_subset.mp h
  apply (bounded m c x (o.inter isClosed_closure.isOpen_compl) ⟨y,g,e⟩).weaken
  exact fun _ j => ⟨⟨j.1,j.2.1⟩,fun v => j.2.2 (subset_closure v.2)⟩

theorem often_ps {A : Dates} (a : Often fun t => t ∈ A) : PS A := by
  obtain ⟨h,v⟩ := a
  refine ⟨h,fun u L => ⟨u,le_rfl,fun j _ _ => ?_⟩⟩
  obtain ⟨t,g,e,k⟩ := v j
  exact ⟨t,k,g,e⟩

theorem scarce_iff (c : Continuous T) (m : Minimal T) (o : IsOpen U) (p : IsOpen V) (x : X) :
    ¬ PS (Diary T x U \ Diary T x V) ↔ closure U ⊆ closure V := by
  refine ⟨fun h => closure_minimal ?_ isClosed_closure,
    fun g => thin_difference c m p (subset_closure.trans g) x⟩
  by_contra e
  exact h (often_ps (thick_difference c m o e x))
end
end Lens

#print axioms Lens.misses_long
#print axioms Lens.frontier_scarce
#print axioms Lens.thin_difference
#print axioms Lens.thick_difference
#print axioms Lens.often_ps
#print axioms Lens.scarce_iff
