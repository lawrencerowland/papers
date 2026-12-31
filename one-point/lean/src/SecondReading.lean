import ReserveDigits
/-! A second reading removes a closed set inside the common region. Across every setting each orbit has at most one possible removal, and panel starts have none in positive time. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {n i j m k t : ℕ} {g h y z w : Hue} {D E : Shade}
variable (key₀ : Word)
variable [Layout] {x v : Tape} {A B : Bank} {s : Word} {K J U V : Set Tape} {r : ℕ → ℕ}


def heart : Set Tape := screened (rule₀ ∩ rule₁)

def markedPart : Set Tape :=
  {x ∈ heart | phaseScreen x 2 = 1 ∧ phaseScreen x 3 = 1 ∧ x ∈ (appointment key₀)}

def letsThrough (w : Hue) : Set Tape :=
  {x | x ∉ (markedPart key₀) ∨ ∃ n, x ∉ cut n ∧ ∃ k ≥ n, phaseScreen x (placeOf w k) ≠ 1}

def secondTarget (r : ℕ → ℕ) (z w : Hue) := dialTarget r z ∩ letsThrough key₀ (keyed w)

theorem heart_subset (r : ℕ → ℕ) (z : Hue) : heart ⊆ dialTarget r z :=
  subset_union_left _ _

theorem marked_closed : IsClosed (markedPart key₀) :=
  (screen_closed_open (first_rules.1.inter first_rules.2)).1.inter
    ((isClosed_eq ((continuous_apply 2).comp phase_cont) continuous_const).inter
      ((isClosed_eq ((continuous_apply 3).comp phase_cont) continuous_const).inter (appointment_closed key₀)))

theorem unlit_place (k : ℕ) :
    IsOpen {p : Hue × Tape | phaseScreen p.2 (placeOf p.1 k) ≠ 1} := by
  have e : {p : Hue × Tape | phaseScreen p.2 (placeOf p.1 k) ≠ 1} =
      ⋃ i : ℕ, {p : Hue × Tape | placeOf p.1 k = i ∧ phaseScreen p.2 i ≠ 1} := by
    ext p
    simp only [mem_setOf_eq,mem_iUnion]
    exact ⟨fun h => ⟨_,rfl,h⟩,by rintro ⟨i,rfl,h⟩;exact h⟩
  rw [e]
  refine isOpen_iUnion fun i => ?_
  exact ((isOpen_discrete ({i} : Set ℕ)).preimage ((place_cont k).comp continuous_fst)).inter
    (isOpen_compl_singleton.preimage ((continuous_apply i).comp (phase_cont.comp continuous_snd)))

theorem let_open : IsOpen {p : Hue × Tape | p.2 ∈ letsThrough key₀ p.1} := by
  have e : {p : Hue × Tape | p.2 ∈ letsThrough key₀ p.1} =
      Prod.snd ⁻¹' (markedPart key₀)ᶜ ∪ ⋃ n : ℕ, Prod.snd ⁻¹' (cut n)ᶜ ∩
        (⋃ k ≥ n, {p : Hue × Tape | phaseScreen p.2 (placeOf p.1 k) ≠ 1}) := by
    ext p
    simp only [letsThrough,mem_setOf_eq,mem_union,mem_preimage,mem_compl_iff,mem_inter_iff,mem_iUnion,exists_prop]
  rw [e]
  exact ((marked_closed key₀).isOpen_compl.preimage continuous_snd).union (isOpen_iUnion fun n =>
    ((cut_closed n).isOpen_compl.preimage continuous_snd).inter
      (isOpen_iUnion fun k => isOpen_iUnion fun _ => unlit_place k))

theorem second_open (r : ℕ → ℕ) :
    IsOpen {p : (Hue × Hue) × Tape | p.2 ∈ secondTarget key₀ r p.1.1 p.1.2} :=
  ((dial_open r).preimage (continuous_fst.fst.prod_mk continuous_snd)).inter
    ((let_open key₀).preimage ((keyed_cont.comp continuous_fst.snd).prod_mk continuous_snd))

theorem second_opens (r : ℕ → ℕ) (z w : Hue) : IsOpen (secondTarget key₀ r z w) :=
  (second_open key₀ r).preimage (show Continuous (fun x : Tape => ((z,w),x)) from
    continuous_const.prod_mk continuous_id)

theorem on_zero (w : Hue) (a : x ∈ alignedStarts) :
    x ∈ letsThrough key₀ w ↔ x ∉ (markedPart key₀) := by
  refine ⟨?_,Or.inl⟩
  rintro (h|⟨n,b,_⟩)
  · exact h
  exact (b (mem_iInter.mp a n)).elim

theorem enters_when_clear (w : Hue) (a : x ∈ alignedStarts) (d : 0 < t)
    (h : ∀ i ≥ t, phaseScreen (nextBit^[t] x) (placeOf w i) = 0) :
    nextBit^[t] x ∈ letsThrough key₀ w := by
  have e : ∃ n, nextBit^[t] x ∉ cut n := by
    by_contra! q
    exact cut_transverse a _ d (mem_iInter.mpr q)
  obtain ⟨n,p⟩ := e
  refine Or.inr ⟨n,p,t+n,Nat.le_add_left _ _,?_⟩
  rw [h _ (Nat.le_add_right _ _)]
  exact zero_ne_one

theorem all_clear (w : Hue) (b : x ∈ board) (d : 0 < t) :
    nextBit^[t] x ∈ letsThrough key₀ w :=
  enters_when_clear key₀ w (board_aligned b) d fun i h =>
    board_tail b d (by have := place_high w i;omega)

theorem second_diary (r : ℕ → ℕ) (z w : Hue) (b : x ∈ board) :
    Diary nextBit x (secondTarget key₀ r z w) = Diary nextBit x (dialTarget r z) := by
  ext t
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,all_clear key₀ _ b h.1⟩⟩
end
end Lens

#print axioms Lens.heart_subset
#print axioms Lens.marked_closed
#print axioms Lens.unlit_place
#print axioms Lens.let_open
#print axioms Lens.second_open
#print axioms Lens.second_opens
#print axioms Lens.on_zero
#print axioms Lens.enters_when_clear
#print axioms Lens.all_clear
#print axioms Lens.second_diary
