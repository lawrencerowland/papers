import SecondReading
/-! Every setting of the second control has the same closure and the same finite entrance tests on every orbit. Both controls preserve all restricted static comparisons at aligned starts. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {n i j m k t : ℕ} {g h y z w : Hue} {D E : Shade}
variable (key₀ : Word)
variable [Layout] {x v : Tape} {A B : Bank} {s : Word} {K J U V : Set Tape} {r : ℕ → ℕ}


def safeHeart : Shade := {g ∈ rule₀ ∩ rule₁ | ¬ (g 2 = 1 ∧ g 3 = 1)}

theorem safe_inner : spanOf innerList ⊆ safeHeart := by
  let F : Shade := {g | g 2 = 1 ∧ g 3 = 1}
  have d : IsOpen F := ((isOpen_discrete ({1} : Set Digit)).preimage
    (show Continuous (fun g : Hue => g 2) from continuous_apply 2)).inter
    ((isOpen_discrete ({1} : Set Digit)).preimage
      (show Continuous (fun g : Hue => g 3) from continuous_apply 3))
  apply closure_minimal _ ((first_rules.1.inter first_rules.2).1.inter d.isClosed_compl)
  rintro _ ⟨i,rfl⟩
  refine ⟨inner_allowed (mem_range_self _),fun b => ?_⟩
  have h : dot i 0 = 1 ∧ dot i 1 = 1 := b
  by_cases q : i = 0
  · subst i;exact zero_ne_one (α:=Digit) h.2
  · simp [dot,Ne.symm q] at h

theorem second_inside (r : ℕ → ℕ) (z w : Hue) (b : x ∈ alignedStarts) :
    x ∈ secondTarget key₀ r z w ↔ x ∈ heart \ (markedPart key₀) := by
  exact and_congr (window_initial _ _ _ _ b) (on_zero key₀ _ b)

theorem second_bounds (r : ℕ → ℕ) (z w : Hue) :
    screened safeHeart ∩ alignedStarts ⊆ secondTarget key₀ r z w ∧
    secondTarget key₀ r z w ∩ alignedStarts ⊆ screened (rule₀ ∩ rule₁) := by
  refine ⟨?_,fun _ h => ((second_inside key₀ _ _ _ h.2).mp h.1).1⟩
  rintro x ⟨⟨a,h,l⟩,b⟩
  refine (second_inside key₀ _ _ _ b).mpr ⟨⟨a,h⟩,fun t => l ?_⟩
  rw [←phase_now b]
  exact ⟨t.2.1,t.2.2.1⟩

theorem same_outer (r : ℕ → ℕ) (z w : Hue) :
    closure (secondTarget key₀ r z w) = closure (dialTarget r z) := by
  refine Subset.antisymm (closure_mono (inter_subset_left _ _))
    (closure_minimal ?_ isClosed_closure)
  intro x b
  apply mem_closure_iff.mpr
  intro V o q
  obtain ⟨t,d,h,l⟩ := tape_minimal origin _
    (o.inter (window_open r first_rules.1 first_rules.2 (allowance z))) ⟨x,q,b⟩
  exact ⟨_,h,l,all_clear key₀ _ (mem_range_self _) d⟩

theorem second_regular (d : largeSteps r) (z w : Hue) :
    interior (closure (secondTarget key₀ r z w)) = dialTarget r z := by
  rw [same_outer key₀]
  exact (same_dial d).2.1 z |>.2.2

theorem second_boundary (d : largeSteps r) (z y w : Hue) :
    frontier (secondTarget key₀ r z w) = frontier (secondTarget key₀ r y w) := by
  have e (a) : frontier (secondTarget key₀ r a w) = frontier (dialTarget r a) ∪ (letsThrough key₀ (keyed w))ᶜ := by
    rw [frontier,(second_opens key₀ r a w).interior_eq,same_outer key₀,frontier,
      (show IsOpen (dialTarget r a) from (same_dial d).2.1 a |>.2.1).interior_eq]
    ext x
    constructor
    · intro h
      by_cases u : x ∈ letsThrough key₀ (keyed w)
      · exact Or.inl ⟨h.1,fun j => h.2 ⟨j,u⟩⟩
      · exact Or.inr u
    rintro (p|p)
    · exact ⟨p.1,fun j => p.2 j.1⟩
    have l : x ∈ (markedPart key₀) := by_contra fun k => p (Or.inl k)
    exact ⟨subset_closure (heart_subset _ _ l.1),fun j => p j.2⟩
  rw [e,e,(same_dial d).2.2.1 z y]

theorem second_static (d : largeSteps r) (z y w g : Hue) (h : x ∈ alignedStarts) (V : Set Tape) :
    identicalMarks x (secondTarget key₀ r z w ∩ V) (secondTarget key₀ r y g ∩ V) ∧
    identicalMarks x (closure (secondTarget key₀ r z w) ∩ V) (closure (secondTarget key₀ r y g) ∩ V) := by
  rw [same_outer key₀,same_outer key₀]
  refine ⟨cut_agreement h (fun _ a => and_congr_left' ?_),
    ((same_dial d).2.2.2.1 _ h z y V).2⟩
  exact (second_inside key₀ _ _ _ a).trans (second_inside key₀ _ _ _ a).symm

theorem second_finite (d : largeSteps r) (z w : Hue) (x : Tape) (n : ℕ) :
    entryCost nextBit x (secondTarget key₀ r z w) n ↔ entryCost nextBit x (dialTarget r z) n := by
  have a := ((same_dial d).2.1 z).2.1
  exact ⟨entry_monotone continuous_next tape_minimal (second_opens key₀ r z w) a (same_outer key₀ _ _ _).subset,
    entry_monotone continuous_next tape_minimal a (second_opens key₀ r z w) (same_outer key₀ _ _ _).symm.subset⟩
end
end Lens

#print axioms Lens.safe_inner
#print axioms Lens.second_inside
#print axioms Lens.second_bounds
#print axioms Lens.same_outer
#print axioms Lens.second_regular
#print axioms Lens.second_boundary
#print axioms Lens.second_static
#print axioms Lens.second_finite
