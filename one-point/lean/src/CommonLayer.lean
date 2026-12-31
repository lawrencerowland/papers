import DistalEntry
import DistinctDials
/-! Finite minimal plans approaching the dial through its open side must fit a single one of its three colour rules. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {r : ℕ → ℕ} {i j t n k m : ℕ} {A B : Bank}
variable {D E M N : Shade} {K J U V : Set Tape} {x y : Tape} {I : Dates}

theorem same_layer_after (b : x ∈ alignedStarts) (q : y ∈ alignedStarts)
    (h : nextBit^[t] x ∈ layer r n) (l : nextBit^[t] y ∈ torch) :
    nextBit^[t] y ∈ layer r n :=
  ⟨l,(read_cut q _ _).mpr ((read_cut b _ _).mp h.2.1),
    fun e => h.2.2 ((read_cut b _ _).mpr ((read_cut q _ _).mp e))⟩

theorem one_layer (g : largeSteps r) (d : D ∩ E ⊆ M) (h : K ⊆ alignedStarts)
    (a : MapsTo nextBit^[t] K (cut (r m) ∩ dialLamp r D E M)) :
    MapsTo nextBit^[t] K (screened D) ∨ MapsTo nextBit^[t] K (screened E) ∨
    MapsTo nextBit^[t] K (screened (shadeNear m M)) := by
  by_cases b : MapsTo nextBit^[t] K (screened D)
  · exact Or.inl b
  have e : ∃ y ∈ K, nextBit^[t] y ∉ screened D := by
    by_contra! w
    exact b (fun y z => w _ z)
  obtain ⟨y,p,v⟩ := e
  obtain ⟨u,f⟩ := a p
  obtain ⟨n,l,_⟩ := mem_iUnion.mp
    (f.resolve_left (fun z => v ⟨z.1,z.2.1⟩))
  have j : m ≤ n := by
    by_contra! w
    exact l.2.2 (cut_down (g.2.1.monotone w) u)
  have s : MapsTo nextBit^[t] K (screened (dialRule D E M n)) := by
    intro x k
    have q := (a k).2
    have p' := (window_bound _ _ _ _ q).1
    exact (layer_at g.2.1 d (same_layer_after (h p) (h k) l p')).mp q
  rw [dialRule] at s
  split at s
  · exact Or.inl s
  split at s
  · exact Or.inr (Or.inl s)
  refine Or.inr (Or.inr (fun x k => ⟨(s k).1,?_⟩))
  exact near_digits j M (mem_image_of_mem _ (s k).2.2)

theorem finite_rule_entry (g : largeSteps r) (a : IsClopen D) (e : IsClopen E)
    (d : D ∩ E ⊆ M) (f : IsClosed M) (h : K ⊆ alignedStarts) (b : K ⊆ torch)
    (l : K.Finite) (s : separateOn nextBit K) (q : approaches nextBit K (dialLamp r D E M)) :
    K ⊆ screened D ∨ K ⊆ screened E ∨ K ⊆ screened M := by
  by_cases t : K ⊆ screened D
  · exact Or.inl t
  by_cases u : K ⊆ screened E
  · exact Or.inr (Or.inl u)
  refine Or.inr (Or.inr fun x j => ⟨b j,all_digits f (fun m => ?_)⟩)
  obtain ⟨U,o,k,w⟩ := missing_window nextBit (screen_closed_open a).1 l s t
  obtain ⟨V,p,z,c⟩ := missing_window nextBit (screen_closed_open e).1 l s u
  have y : K ⊆ screened (shadeNear m M) := by
    apply closed_entry nextBit (screen_closed_open (near_clopen m M)).1 l s
    intro O v r₁
    have A : K ⊆ (U ∩ V) ∩ (O ∩ cut (r m)) :=
      fun _ a => ⟨⟨k a,z a⟩,r₁ a,mem_iInter.mp (h a) _⟩
    obtain ⟨i,g'⟩ := q _ ((o.inter p).inter (v.inter (exact_cut _).2)) A
    rcases one_layer g d h (m:=m) (t:=i) (fun _ r => ⟨(g' r).1.2.2,(g' r).2⟩) with r|r|r
    · exact (w i (fun _ r' => ⟨(g' r').1.1.1,r r'⟩)).elim
    · exact (c i (fun _ r' => ⟨(g' r').1.1.2,r r'⟩)).elim
    exact ⟨i,fun _ r' => ⟨(g' r').1.2.1,r r'⟩⟩
  exact (y j).2
end
end Lens

#print axioms Lens.same_layer_after
#print axioms Lens.one_layer
#print axioms Lens.finite_rule_entry
