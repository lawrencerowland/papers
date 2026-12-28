import Landscape.Decisions

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map Route
open Detours.Descent (Account)
namespace Landscape

variable {N : Ruler} {d b r e : ℝ} {f g : Plane → ℝ}

variable {F G : TerrainSet}


def accepts (N : Ruler) (f : Plane → ℝ) (b r : ℝ) : Set Candidate :=
  admits N f b ∩ {z | ∀ e, fitsR N f e b → z.1 ≤ r*e}

theorem accepts_closed (hc : Continuous f) : IsClosed (accepts N f b r) := by
  refine (closed_admits hc).inter ?_
  simp only [setOf_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le continuous_fst continuous_const

theorem represented (hne : F.Nonempty) :
    Defensible N F b r ↔ ∃ z : Candidate, ∀ f ∈ F, z ∈ accepts N f b r := by
  rw [split_choice]
  constructor
  · rintro ⟨d,hd,h⟩
    obtain ⟨Z,hZ⟩ := (shared_iff hne).mp hd
    exact ⟨(d,Z),fun f hf => ⟨hZ f hf,fun e he => h e ⟨f,hf,he⟩⟩⟩
  rintro ⟨⟨d,Z⟩,h⟩
  refine ⟨d,(shared_iff hne).mpr ⟨Z,fun f hf => (h f hf).1⟩,?_⟩
  rintro e ⟨f,hf,he⟩
  exact (h f hf).2 e he

theorem smaller (h : Defensible N F b r) (hG : G ⊆ F) : Defensible N G b r := by
  obtain ⟨d,T,ok⟩ := h
  exact ⟨d,T,fun f hf => ok f (hG hf)⟩

/-- One feasible reference map bounds the duration of every recommendation
    for a subfamily containing it. No compactness of the map family is needed. -/
theorem finite_test (hne : F.Nonempty) (hc : ∀ f ∈ F, Continuous f) :
    Defensible N F b r ↔
      ∀ G : TerrainSet, G ⊆ F → G.Finite → G.Nonempty → Defensible N G b r := by
  classical
  refine ⟨fun h _ hg _ _ => smaller h hg,?_⟩
  intro H
  haveI : CompactSpace frame := isCompact_iff_compactSpace.mp frame_compact
  obtain ⟨a,ha⟩ := hne
  obtain ⟨d,T,hT⟩ := H {a} (singleton_subset_iff.mpr ha) (finite_singleton a)
    (singleton_nonempty a)
  have fit : fitsR N a d b := ⟨T,(hT a (mem_singleton _)).1⟩
  let K : Set Candidate := Icc (2:ℝ) (r*d) ×ˢ univ
  have compact : IsCompact K := isCompact_Icc.prod isCompact_univ
  let sets (f : F) := accepts N f.val b r
  have inter (A : Finset F) : (K ∩ ⋂ f ∈ A, sets f).Nonempty := by
    let G : TerrainSet := insert a (Subtype.val '' (↑A : Set F))
    have hG : G ⊆ F := insert_subset ha (image_subset_iff.mpr fun x _ => x.property)
    have finite : G.Finite := ((A.finite_toSet).image Subtype.val).insert _
    have he : a ∈ G := mem_insert _ _
    obtain ⟨z,hz⟩ := (represented (show G.Nonempty from ⟨_,he⟩)).mp
      (H G hG finite ⟨a,he⟩)
    have hbound : z.1 ∈ Icc (2:ℝ) (r*d) :=
      ⟨(hz a he).1.1,(hz a he).2 d fit⟩
    refine ⟨z,⟨hbound,mem_univ _⟩,mem_iInter.mpr fun f => mem_iInter.mpr fun hf => ?_⟩
    exact hz f.val (mem_insert_of_mem _ (mem_image_of_mem _ hf))
  obtain ⟨z,_,hz⟩ := compact.inter_iInter_nonempty sets
    (fun f => accepts_closed (hc f f.property)) inter
  exact (represented ⟨a,ha⟩).mpr ⟨z,fun f hf => mem_iInter.mp hz ⟨f,hf⟩⟩

/-- 'Account' uses descent. This link to the original positive variation
    definition applies because both summits have the same height. -/
theorem ascent_iff (hf : Admissible f) (T : Journey N P Q d) :
    Account (f ∘ T.go) 0 d b ↔ climbsAtMost f T b :=
  T.bill.symm.trans (Climb.Map.ascent hf T)

theorem recommendation_iff (ha : ∀ f ∈ F, Admissible f) :
    Defensible N F b r ↔
      ∃ d, ∃ T : Journey N P Q d, ∀ f ∈ F,
        climbsAtMost f T b ∧ ∀ e, ∀ U : Journey N P Q e, climbsAtMost f U b → d ≤ r*e := by
  unfold Defensible
  apply exists_congr; intro d
  apply exists_congr; intro T
  apply forall_congr'; intro f
  apply forall_congr'; intro hf
  simp only [ascent_iff (ha f hf)]

end Landscape
