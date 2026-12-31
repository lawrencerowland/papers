import EssentialTwins
/-! The observation extension can merge points over the same position. It preserves and reflects proximality when the ambiguous position never returns exactly. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open Chorus
variable {X : Type} [TopologicalSpace X] {T : X → X} {a x y : X} {f : X → Bool} {K : Set X}
variable {n : ℕ}
variable [CompactSpace X] [T2Space X]

theorem pair_image {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace Y] [T2Space Z] {T : X → X} {S : Y → Y} {g : (X → X) → Z}
    {h : (Y → Y) → Z} (a : Continuous g) (b : Continuous h)
    (m : ∀ n : ℕ, g (T^[n]) = h (S^[n])) {p : X → X} (u : p ∈ envelope T) :
    ∃ q ∈ envelope S, h q = g p := by
  have d : envelope T ⊆ g ⁻¹' (h '' envelope S) := by
    apply closure_minimal _ (((envelope_compact _).image b).isClosed.preimage a)
    rintro _ ⟨i,rfl⟩
    exact ⟨_,time_in _ i,(m i).symm⟩
  exact d u

theorem meet_equivalence {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [CompactSpace X] [CompactSpace Y] {T : X → X} {S : Y → Y} {u : X → Y} {x y : X}
    (c : Continuous u) (w : Semiconj u T S)
    (b : ∀ x y, u x = u y → ∃ i : ℕ, T^[i] x = T^[i] y) (r : Continuous T) :
    meetAt T x y ↔ meetAt S (u x) (u y) := by
  let g := fun p : X → X => (u (p x),u (p y))
  let h := fun q : Y → Y => (q (u x),q (u y))
  have d : Continuous g := (c.comp (continuous_apply _)).prod_mk (c.comp (continuous_apply _))
  have e : Continuous h := (continuous_apply _).prod_mk (continuous_apply _)
  have l (n : ℕ) : g (T^[n]) = h (S^[n]) :=
    Prod.ext (w.iterate_right n x) (w.iterate_right n y)
  constructor
  · rintro ⟨p,a,z⟩
    obtain ⟨q,v,f⟩ := pair_image d e l a
    exact ⟨q,v,(congrArg Prod.fst f).trans
      ((congrArg u z).trans (congrArg Prod.snd f).symm)⟩
  · rintro ⟨q,a,z⟩
    obtain ⟨p,v,f⟩ := pair_image e d (fun n => (l n).symm) a
    obtain ⟨i,k⟩ := b (p x) (p y) ((congrArg Prod.fst f).trans
      (z.trans (congrArg Prod.snd f).symm))
    exact ⟨_,time_after r v i,k⟩

theorem lift_meet (c : Continuous T) (l : quietOff f a)
    (h : ∀ i : ℕ, 0 < i → T^[i] a ≠ a) {u v : Extension T f a} :
    meetAt (go c f a) u v ↔ meetAt T (forgetBit u) (forgetBit v) := by
  apply meet_equivalence forgetBit_cont (forgetBit_comm c f a) _ (go_cont c f a)
  intro y z e
  by_cases d : forgetBit y ∈ avoids T a
  · exact ⟨0,single_above c l d e⟩
  rw [avoids,mem_setOf_eq] at d
  push_neg at d
  obtain ⟨i,g⟩ := d
  refine ⟨i+1,?_⟩
  rw [iterate_succ_apply',iterate_succ_apply']
  apply away_positive c l
  · rw [(forgetBit_comm c f a).iterate_right,g]
    exact h
  · rw [(forgetBit_comm c f a).iterate_right,(forgetBit_comm c f a).iterate_right,e]
end
end Lens

#print axioms Lens.pair_image
#print axioms Lens.meet_equivalence
#print axioms Lens.lift_meet
