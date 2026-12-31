import FaithfulInputs
/-! The adverse family can be a topological copy of Cantor space inside the dark panel. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {P X : Type} [TopologicalSpace P] {S : Set (P × Album)}
variable {n m i k : ℕ} {H J : Album} {D : Shade}
open MeasureTheory Metric
variable {j : P → Baire} {q : P} [Layout]
variable {R : Set (P × Hue)} {z : Hue}

theorem distinctive_mates (v : Continuous j) (w : Injective j) (a : AnalyticSet R)
    (s : ∀ q, ∃ z, (q,z) ∈ R) :
    ∃ u : P → Tape, Continuous u ∧ Injective u ∧ (∀ q, u q ∈ board ∧ u q ∈ strip) ∧
      (∀ q D, available nextBit torch screen (u q) D ↔
        D = univ ∨ ∃ z ∈ D, (q,z) ∈ R) ∧
      ∀ q z, mate nextBit torch screen (u q) z ↔ (q,z) ∈ R := by
  let e : P × Hue → P × Album := fun p => (p.1,plainBook p.2)
  have b : Continuous e := continuous_fst.prod_mk (continuous_pi fun _ => continuous_snd)
  obtain ⟨u,c,i,l,h,g⟩ := distinct_tapes v w (a.image_of_continuous b) (by
    intro q;obtain ⟨z,p⟩ := s q;exact ⟨_,⟨(q,z),p,rfl⟩⟩)
  have d (q : P) (D : Shade) : available nextBit torch screen (u q) D ↔
      D = univ ∨ ∃ z ∈ D, (q,z) ∈ R := by
    rw [h]
    apply or_congr_right
    constructor
    · rintro ⟨H,⟨⟨q',z⟩,t,p⟩,f⟩
      change (q',plainBook z) = (q,H) at p
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
      rw [plain_span] at f
      exact ⟨_,f (mem_singleton z),t⟩
    · rintro ⟨z,t,p⟩
      exact ⟨_,⟨(q,z),p,rfl⟩,by change spanOf (plainBook z) ⊆ _;rwa [plain_span,singleton_subset_iff]⟩
  refine ⟨u,c,i,fun q => ⟨l q,on_board (l q)⟩,d,fun q z => ?_⟩
  constructor
  · rintro ⟨y,h,rfl,t⟩
    have r : available nextBit torch screen (u q) {screen y} :=
      ⟨{y},singleton_subset_iff.mpr h,Chorus.singleton_back continuous_next tape_minimal t,by simp⟩
    obtain ⟨x,b,z⟩ := ((d _ _).mp r).resolve_left (singleton_proper _)
    rwa [show x = screen y from b] at z
  · intro r
    obtain ⟨f,_,p,t,w⟩ := g q (plainBook z) ⟨(q,z),r,rfl⟩
    have m := w {z} isClosed_singleton (by rw [plain_span])
    rw [image_singleton] at m
    exact ⟨_,t (mem_range_self z),p z,Chorus.singleton_forward m⟩

theorem distinctive_family : ∃ f, Injective f ∧ fixedFamily f := by
  obtain ⟨j,v,w⟩ := script_input
  obtain ⟨f,c,i,e,t,d⟩ := distinctive_mates v w forest_analytic forest_total
  refine ⟨f,i,c,e,fun x D => (t x D).trans ⟨?_,Or.inr⟩,d⟩
  rintro (rfl|b)
  · obtain ⟨y,b⟩ := forest_total x
    exact ⟨_,mem_univ _,b⟩
  · exact b
end
end Lens

#print axioms Lens.distinctive_mates
#print axioms Lens.distinctive_family
