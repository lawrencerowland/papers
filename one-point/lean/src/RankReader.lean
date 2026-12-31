import RankCopies
import TapeFilters
/-! Each programmed tape has rank-by-rank witnesses for every successful colour restriction, including arbitrary sets of colours. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {q : P} {j₀ : P → Baire} {S : Set (P × Album)}
variable {C : ClosedInput} {o y₀ : Baire} {J : Set ℕ} {H : Album}
variable [Layout]
variable {K : Set Tape} {W : Dates} {D : Set Hue}

def rankReady (x : Tape) := x ∈ board ∧
  ∀ V : Shade, available nextBit torch screen x V →
    ∃ K ⊆ screened V, everyRank x K

theorem screen_closed_open (h : IsClopen V) : IsClopen (screened V) :=
  torch_clopen.inter (h.preimage screen_cont)

theorem allowed_iff (x : Tape) (V : Shade) :
    available nextBit torch screen x V ↔ Chorus.found nextBit x (screened V) := by
  constructor
  · rintro ⟨K,b,e,l⟩
    exact ⟨_,fun _ j => ⟨b j,l (mem_image_of_mem _ j)⟩,e⟩
  · rintro ⟨K,b,e⟩
    exact ⟨_,fun _ j => (b j).1,e,image_subset_iff.mpr fun _ j => (b j).2⟩

theorem admitted_section (b : depicts C j₀ S) (e : (q,H) ∈ S) :
    ∃ s, pick s vault ∧ describes s H ∧
      everyRank (beginTape (deposit (Nodes.graph C (j₀ q))))
        (litTape (deposit (Nodes.graph C (j₀ q))) s (H 0) '' spanOf H) := by
  obtain ⟨y,r,h⟩ := b.2 _ _ e
  obtain ⟨s,d,w,p⟩ := select_branch r vault
  let A := deposit (Nodes.graph C (j₀ q))
  have g : certified A s vault := ⟨d,by dsimp only [A];rwa [deposited]⟩
  have a := along w p h
  exact ⟨s,d,a,rank_palette (Or.inl rfl) g (begins H 0) isClosed_closure.isCompact
    (branch_ready d a _)⟩

theorem rank_ready (a : IsClosed C) (b : depicts C j₀ S) (q : P) :
    rankReady (beginTape (deposit (Nodes.graph C (j₀ q)))) := by
  refine ⟨mem_range_self _,fun V v => ?_⟩
  rcases (permitted_tape a b).mp v with rfl|⟨H,e,d⟩
  · obtain ⟨s,z,w⟩ := full_rank_section
    exact ⟨_,range_subset_iff.mpr fun _ => ⟨light_on _ _ _ _,mem_univ _⟩,w _⟩
  obtain ⟨s,_,_,w⟩ := admitted_section b e
  refine ⟨_,?_,w⟩
  rintro _ ⟨y,h,rfl⟩
  exact ⟨light_on _ _ _ _,show screen _ ∈ V from (own_screen _ _ _ _).symm ▸ d h⟩

theorem larger_diary {X : Type} {T : X → X} {x : X} {U V : Set X} (g : U ⊆ V)
    (c : Diary T x U ∈ central) : Diary T x V ∈ central := by
  obtain ⟨Y,e,r,m,S,b,p,y,F,o,v,d⟩ := c
  exact ⟨Y,e,r,m,S,b,p,y,F,o,v,fun i l h => ⟨l,g (d i l h).2⟩⟩

theorem screened_layer {x : Tape} {r : ℕ → ℕ} {I : Dates}
    (b : rankReady x) (o : IsClopen V) (g : StrictMono r) (w : I.Infinite) :
    Diary nextBit x (layers r I ∩ screened V) ∈ central ↔ Chorus.found nextBit x (screened V) := by
  constructor
  · exact fun a => (Chorus.target continuous_next (screen_closed_open o)).mp
      (larger_diary (inter_subset_right _ _) a)
  · intro a
    obtain ⟨K,e,h⟩ := b.2 V ((allowed_iff x V).mpr a)
    exact band_success (board_aligned b.1) h (screen_closed_open o).2 e (inter_subset_left _ _) g w

end
end Lens

#print axioms Lens.screen_closed_open
#print axioms Lens.allowed_iff
#print axioms Lens.admitted_section
#print axioms Lens.rank_ready
#print axioms Lens.larger_diary
#print axioms Lens.screened_layer
