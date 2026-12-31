import MetricDisplay
import ExactEntries
/-! One intrinsic question for each finite budget, preserving the particular marks under projection. Only the closure of the open question matters. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}
variable [CompactSpace X] [T2Space X]
variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {S : Y → Y}
variable {f : X → Y} {L D : Set Y}
open Chorus

theorem thin_entry (c : Continuous T) (m : Minimal T) (o : IsOpen U)
    (r : K.Finite) (h : carries T x K) (l : approaches T K U) :
    ∃ J ⊆ K, irredundant T x J ∧ J ⊆ closure U ∧ approaches T J U := by
  letI : Nonempty X := ⟨x⟩
  obtain ⟨Z,d,S,p⟩ := single_display c m (D:=fun _ : Unit => U) (fun _ => o)
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp d.isCompact
  obtain ⟨y,rfl⟩ := p.onto x
  obtain ⟨v,f,g⟩ := p.codes ()
  exact extract_entry p.cont c m o p.projection p.respects p.fibres v f g r h l

theorem entry_order (c : Continuous T) (m : Minimal T) (o : IsOpen U)
    (v : IsOpen V) (d : closure U ⊆ closure V) (r : K.Finite)
    (h : carries T x K) (l : approaches T K U) : approaches T K V := by
  intro W b e
  obtain ⟨t,q⟩ := l W b e
  have p := shift_move c h (b.inter o) q
  obtain ⟨u,j,g⟩ := finite_avoid c m v r (often_ps p) (fun _ a => a.1)
  refine ⟨u,fun y a => ?_⟩
  have w := j.2.2 y a
  refine ⟨w.1,?_⟩
  by_contra k
  exact g y a (by rw [v.frontier_eq];exact ⟨d (subset_closure w.2),k⟩)

theorem entry_monotone (c : Continuous T) (m : Minimal T) (o : IsOpen U)
    (v : IsOpen V) (d : closure U ⊆ closure V) (e : entryCost T x U n) :
    entryCost T x V n := by
  obtain ⟨y,b,h,j⟩ := e
  exact ⟨y,b.trans d,h,entry_order c m o v d (finite_range _) h j⟩

theorem entry_from_inside (h : finiteTest T x U n) : entryCost T x U n := by
  obtain ⟨y,b,r⟩ := h
  exact ⟨_,b.trans subset_closure,r,fun V _ e => ⟨0,fun _ q => ⟨e q,b q⟩⟩⟩

theorem entry_price_rules (c : Continuous T) (m : Minimal T) (o : IsOpen U)
    (x : X) (n : ℕ) :
    (finiteTest T x U n → entryCost T x U n) ∧
    (entryCost T x U n → Diary T x U ∈ central ∧ finiteTest T x (closure U) n) ∧
    (entryCost T x U 0 ↔ finiteTest T x (closure U) 0) :=
  ⟨entry_from_inside,fun a => ⟨entry_passes c o a,entry_lower a⟩,entry_first m o⟩
end
end Lens

#print axioms Lens.thin_entry
#print axioms Lens.entry_order
#print axioms Lens.entry_monotone
#print axioms Lens.entry_from_inside
#print axioms Lens.entry_price_rules
