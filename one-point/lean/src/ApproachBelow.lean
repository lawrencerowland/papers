import LandingTrace
/-! A finite team upstairs can enter an open target downstairs while returning together. Discard the exceptional visits of each of finitely many marks. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}
variable [CompactSpace X] [T2Space X]
variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {S : Y → Y}
variable {f : X → Y} {L D : Set Y}
open Chorus
variable {y₀ : Y}

theorem finite_avoid (s : Continuous S) (m : Minimal S) (o : IsOpen D)
    (a : L.Finite) {A : Dates} (h : PS A) (b : ∀ t ∈ A, 0 < t) :
    ∃ t ∈ A, ∀ y ∈ L, S^[t] y ∉ frontier D := by
  by_contra! e
  have u : A ⊆ ⋃ y ∈ L, Diary S y (frontier D) := by
    intro t v
    obtain ⟨y,k,r⟩ := e t v
    exact mem_iUnion₂.mpr ⟨y,k,b t v,r⟩
  obtain ⟨y,_,w⟩ := PS.finite_union a (h.up u)
  exact frontier_scarce s m o y w

theorem approach_down (s : Continuous S) (m : Minimal S) (o : IsOpen D) (a : Continuous f)
    (w : Semiconj f T S) (l : IsOpen U) (b : U ⊆ f ⁻¹' closure D)
    (h : carries T x K) (q : K ⊆ U) (g : (f '' K).Finite) :
    approaches S (f '' K) D := by
  intro V p e
  have j : K ⊆ U ∩ f ⁻¹' V := subset_inter q (image_subset_iff.mp e)
  have v := h.2.2 _ (l.inter (p.preimage a)) j
  obtain ⟨t,u,d⟩ := finite_avoid s m o g (often_ps v) (fun _ r => r.1)
  refine ⟨t,?_⟩
  rintro _ ⟨y,k,rfl⟩
  have i := u.2.2 _ k
  have r := d _ (mem_image_of_mem f k)
  rw [o.frontier_eq,← w.iterate_right] at r
  rw [← w.iterate_right]
  exact ⟨i.2,by by_contra a';exact r ⟨b i.1,a'⟩⟩

def entryCost (S : Y → Y) (x : Y) (D : Set Y) (n : ℕ) :=
  ∃ y : Fin (n+1) → Y, range y ⊆ closure D ∧ carries S x (range y) ∧
    approaches S (range y) D

theorem entry_lower (a : entryCost S y₀ D n) : finiteTest S y₀ (closure D) n := by
  obtain ⟨y,b,h,_⟩ := a
  exact ⟨y,b,h⟩

theorem entry_passes (s : Continuous S) (o : IsOpen D) (a : entryCost S y₀ D n) :
    Diary S y₀ D ∈ central := by
  obtain ⟨_,_,h,b⟩ := a
  exact approach_success s o h b

theorem entry_first (m : Minimal S) (o : IsOpen D) :
    entryCost S y₀ D 0 ↔ finiteTest S y₀ (closure D) 0 := by
  refine ⟨entry_lower,fun h => ?_⟩
  obtain ⟨y,e,a⟩ := one_iff.mp h
  refine ⟨fun _ => y,?_⟩
  rw [range_const]
  refine ⟨singleton_subset_iff.mpr e,a,fun V b g => ?_⟩
  obtain ⟨t,_,k⟩ := m y _ (b.inter o) (mem_closure_iff.mp e V b (g (mem_singleton _)))
  exact ⟨t,by rintro _ rfl;exact k⟩
end
end Lens

#print axioms Lens.finite_avoid
#print axioms Lens.approach_down
#print axioms Lens.entry_lower
#print axioms Lens.entry_passes
#print axioms Lens.entry_first
