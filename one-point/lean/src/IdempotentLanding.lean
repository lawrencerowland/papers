import Landing
/-! Every family of simultaneous coincidences can be preserved at an idempotent that maps the start and the entire plan into the plan. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}
variable [CompactSpace X] [T2Space X]

theorem repeat_map {S : Set (X → X)} (b : S.Nonempty) (l : IsCompact S)
    (w : ∀ p ∈ S, ∀ q ∈ S, p ∘ q ∈ S) : ∃ p ∈ S, p ∘ p = p := by
  letI : Semigroup (X → X) := { mul := Function.comp, mul_assoc := fun _ _ _ => rfl }
  exact exists_idempotent_in_compact_subsemigroup before_cont S b l w

theorem landing_idem (c : Continuous T) (h : Chorus.carries T x K) (v : p ∈ envelope T) :
    ∃ q ∈ envelope T, q ∘ p ∈ land x K K ∧ (q ∘ p) ∘ (q ∘ p) = q ∘ p := by
  let S := (fun q => q ∘ p) '' envelope T ∩ land x K K
  have b : S.Nonempty := by
    obtain ⟨q,a,w⟩ := exact_land c h v
    exact ⟨_,mem_image_of_mem _ a,w⟩
  have l : IsCompact S := ((envelope_compact T).image (before_cont p)).inter_right
    (land_closed x K h.1)
  have w : ∀ f ∈ S, ∀ g ∈ S, f ∘ g ∈ S := by
    rintro _ ⟨⟨q,d,rfl⟩,u⟩ _ ⟨⟨r,e,rfl⟩,z⟩
    exact ⟨⟨_,composed c (composed c d v) e,rfl⟩,u.2 z.1,u.2.comp z.2⟩
  obtain ⟨_,⟨⟨q,d,rfl⟩,u⟩,g⟩ := repeat_map b l w
  exact ⟨q,d,u,g⟩

theorem meet_fixed (c : Continuous T) (h : Chorus.carries T x K) (v : meetAt T x y) :
    ∃ z ∈ K, ∃ p ∈ envelope T, p x = z ∧ p y = z ∧ p z = z := by
  obtain ⟨p,d,a⟩ := v
  obtain ⟨q,b,l,e⟩ := landing_idem c h d
  exact ⟨_,l.1,_,composed c b d,rfl,congrArg q a.symm,congrFun e x⟩

theorem essential_by_pairs (c : Continuous T) (h : Chorus.carries T x K)
    (a : ∀ y ∈ K, meetAt T x y) (d : separateOn T K) :
    irredundant T x K := by
  refine ⟨h,fun J b w => Subset.antisymm b (fun y e => ?_)⟩
  obtain ⟨z,l,p,v,_,q,r⟩ := meet_fixed c w (a y e)
  exact (d p v e (b l) (q.trans r.symm)).symm ▸ l
end
end Lens

#print axioms Lens.repeat_map
#print axioms Lens.landing_idem
#print axioms Lens.meet_fixed
#print axioms Lens.essential_by_pairs
