import BoundaryCost
/-! Finite minimal plans in a clopen resolution project to exactly the finite minimal plans which can approach through the given open set. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}
variable [CompactSpace X] [T2Space X]
variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {S : Y → Y}
variable {f : X → Y} {L D : Set Y}
open Chorus

theorem actual_lift (c : Continuous T) (s : Continuous S) (o : IsOpen D)
    (a : Continuous f) (w : Semiconj f T S) (b : proximalFibres T f)
    (d : IsClosed U) (e : f ⁻¹' D ⊆ U) (r : L.Finite) (h : irredundant S (f x) L)
    (l : approaches S L D) : ∃ K ⊆ U, irredundant T x K ∧ BijOn f K L := by
  obtain ⟨K,g,v⟩ := pare (above_visits s o h.1 l c)
  have u := g.trans (inside_visits a w h.1.1 d e)
  have t : f '' K ⊆ L := image_subset_iff.mpr (u.trans (inter_subset_right _ _))
  exact ⟨_,u.trans (inter_subset_left _ _),v,image_subset_iff.mp t,finite_marks_survive c v b (r.subset t),
    (h.2 _ t (down a w v.1)).symm.subset⟩

theorem actual_resolution (c : Continuous T) (s : Continuous S) (m : Minimal S) (o : IsOpen D)
    (a : Continuous f) (w : Semiconj f T S) (b : proximalFibres T f)
    (d : IsClopen U) (e : f ⁻¹' D ⊆ U) (g : U ⊆ f ⁻¹' closure D) (r : L.Finite) :
    (L ⊆ closure D ∧ irredundant S (f x) L ∧ approaches S L D) ↔
      ∃ K ⊆ U, irredundant T x K ∧ f '' K = L := by
  constructor
  · rintro ⟨_,h,l⟩
    obtain ⟨K,t,j,q⟩ := actual_lift c s o a w b d.1 e r h l
    exact ⟨K,t,j,Subset.antisymm (image_subset_iff.mpr q.1) q.2.2⟩
  rintro ⟨K,t,h,rfl⟩
  exact ⟨image_subset_iff.mpr (t.trans g),(finite_down c s a w b h r).1,
    approach_down s m o a w d.2 g h.1 t r⟩

theorem extract_entry (c : Continuous T) (s : Continuous S) (m : Minimal S) (o : IsOpen D)
    (a : Continuous f) (w : Semiconj f T S) (b : proximalFibres T f)
    (d : IsClopen U) (e : f ⁻¹' D ⊆ U) (g : U ⊆ f ⁻¹' closure D) (r : L.Finite)
    (h : carries S (f x) L) (l : approaches S L D) :
    ∃ J ⊆ L, irredundant S (f x) J ∧ J ⊆ closure D ∧ approaches S J D := by
  obtain ⟨K,p,v⟩ := pare (above_visits s o h l c)
  have u := p.trans (inside_visits a w h.1 d.1 e)
  have t : f '' K ⊆ L := image_subset_iff.mpr (u.trans (inter_subset_right _ _))
  obtain ⟨a',h',e'⟩ := (actual_resolution c s m o a w b d e g (r.subset t)).mpr
    ⟨K,u.trans (inter_subset_left _ _),v,rfl⟩
  exact ⟨_,t,h',a',e'⟩
end
end Lens

#print axioms Lens.actual_lift
#print axioms Lens.actual_resolution
#print axioms Lens.extract_entry
