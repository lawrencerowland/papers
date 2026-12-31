import CrossingSemigroup
import OpenStrong
/-! The intermediate closed semigroup condition is exactly the existence of a closed plan passing all finite inspections for a clopen target. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {T f g : X → X} {x y : X} {U K J : Set X}
variable {p q : Inside.Beta} {L R : Set Inside.Beta} {d : ℕ}
variable {V W : Set X} {a b : ℕ} {A : Dates}

def finitePartyPlan (T : X → X) (x : X) (U : Set X) :=
  ∃ K ⊆ U, IsClosed K ∧ inspections T x K K

theorem all_landers (c : Continuous T) (w : IsClosed K) (h : inspections T x K K) :
    cutsLeft (travel T ⁻¹' land x K K) := by
  refine ⟨(land_closed _ _ w).preimage (travel_cont T),?_,?_⟩
  · rintro p ⟨_,a⟩ q ⟨b,g⟩
    rw [mem_preimage,travel_add c]
    exact ⟨a b,a.comp g⟩
  intro M v
  obtain ⟨p,b,_,l⟩ := each_landing c w Subset.rfl h v
  exact ⟨p,l,b⟩

theorem inspections_closed (c : Continuous T) (o : IsOpen U) (h : finitePartyPlan T x U) :
    throughClosed (positiveDates (Diary T x U)) := by
  obtain ⟨K,u,w,b⟩ := h
  exact ⟨_,all_landers c w b,fun _ v => hit_open o (u v.1)⟩

theorem returns_closed (a : A ∈ central) : throughClosed (positiveDates A) := by
  obtain ⟨Y,i,j,r,F,d,m,y,V,o,v,g⟩ := a
  have b : inspections F y {y} {y} :=
    finite_parties d fun _ t => exact_land d (carries_self d m y) t
  obtain ⟨S,w,u⟩ := inspections_closed d o ⟨_,singleton_subset_iff.mpr v,isClosed_singleton,b⟩
  exact ⟨S,w,fun p l => Filter.mem_of_superset (u p l) fun t h => g _ t.property h.2⟩

theorem ideal_inspection
    (h : ∀ L, Inside.minimalLeft L → ∃ p ∈ L, travel T p ∈ land x K K) :
    inspections T x K K := by
  intro F u f V o a
  apply (often_ideals (A:=Chorus.move T x F V)).mpr
  intro M v
  obtain ⟨p,b,e⟩ := h _ v
  have z : travel T p ∈ land x F V := ⟨a e.1,fun _ g => a (e.2 (u g))⟩
  have t : ∀ᶠ t : ℕ+ in p, T^[t.val] ∈ land x F V :=
    travel_limit T p ((land_open _ f o).mem_nhds z)
  exact ⟨p,b,t.mono fun n l => ⟨n.property,l.1,fun _ j => l.2 j⟩⟩

theorem closed_iff_inspections (c : Continuous T) (o : IsClopen U) :
    throughClosed (positiveDates (Diary T x U)) ↔ finitePartyPlan T x U := by
  refine ⟨?_,inspections_closed c o.2⟩
  rintro ⟨S,w,u⟩
  let K := (fun p => travel T p x) '' S
  have b : IsClosed K :=
    (w.1.isCompact.image ((continuous_apply x).comp (travel_cont T))).isClosed
  refine ⟨K,image_subset_iff.mpr (fun p a => (travel_days o).mp (u p a)),b,
    ideal_inspection ?_⟩
  intro M v
  obtain ⟨p,a,l⟩ := w.2.2 M v
  refine ⟨p,l,mem_image_of_mem _ a,?_⟩
  rintro _ ⟨q,g,rfl⟩
  exact ⟨p+q,w.2.1 _ a _ g,congrFun (travel_add c p q) x⟩
end
end Lens

#print axioms Lens.all_landers
#print axioms Lens.inspections_closed
#print axioms Lens.returns_closed
#print axioms Lens.ideal_inspection
#print axioms Lens.closed_iff_inspections
