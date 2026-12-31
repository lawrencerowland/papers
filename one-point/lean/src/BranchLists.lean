import BranchPlaces
/-! One list for a pair of readings. Its mixed colours enforce the first one. A free family of marks in the shared face tests the second. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {n i j m k t : ℕ} {g h y z w : Hue} {D E : Shade}


def edgeMark (z : Hue) (i : ℕ) :=
  writeCode z (fun j => if j < 2 then mixedList i j else if j = 2 then 0 else 1)

theorem edge_locked (z w : Hue) (i : ℕ) : edgeMark z i ∈ locked w := by
  intro k
  have := place_high w k
  simp only [edgeMark,writeCode,if_neg (show ¬placeOf w k < 3 by omega),
    if_neg (show ¬(placeOf w k-3)%2 = 0 by unfold placeOf; omega),
    if_neg (show ¬placeOf w k < 2 by omega),if_neg (show placeOf w k ≠ 2 by omega)]

def branchList (z w : Hue) : Album
  | 0 => edgeMark z 0
  | 1 => edgeMark z 1
  | i+2 => freeFace w (sample i)

theorem branch_cont : Continuous (fun p : Hue × Hue => branchList p.1 p.2) := by
  refine continuous_pi ?_
  rintro (_|_|i)
  · exact (write_cont _).comp continuous_fst
  · exact (write_cont _).comp continuous_fst
  · exact (face_param _).comp continuous_snd

theorem branch_face (z w g : Hue) : freeFace w g ∈ spanOf (branchList z w) := by
  have s : range sample ⊆ freeFace w ⁻¹' spanOf (branchList z w) := by
    rintro _ ⟨i,rfl⟩
    exact begins (branchList z w) (i+2)
  have b : g ∈ spanOf sample := by rw [dense_list];exact mem_univ _
  exact closure_minimal s (isClosed_closure.preimage (face_cont _)) b

theorem branch_locked (z w : Hue) : spanOf (branchList z w) ⊆ locked w := by
  apply closure_minimal _ (locked_closed w)
  rw [range_subset_iff]
  rintro (_|_|i)
  · exact edge_locked z w 0
  · exact edge_locked z w 1
  · exact face_locked _ _

theorem branch_allowed (z w : Hue) : range (branchList z w) ⊆ allowance z := by
  rw [range_subset_iff]
  rintro (_|_|i)
  · exact Or.inr ⟨Or.inr rfl,rfl,code_written _ _⟩
  · exact Or.inr ⟨Or.inl rfl,rfl,code_written _ _⟩
  · exact allowance_in _ (face_in _ _)

theorem branch_separate (z w : Hue) :
    branchList z w 0 ∉ rule₀ ∧ branchList z w 1 ∉ rule₁ := ⟨one_ne_zero,one_ne_zero⟩

theorem branch_identity (v : fitsDial (branchList y w) z) : y = z := by
  rcases v with b|b|b
  · exact ((branch_separate y w).1 (b (mem_range_self _))).elim
  · exact ((branch_separate y w).2 (b (mem_range_self _))).elim
  have t := (b (mem_range_self 0)).resolve_left (fun u => (branch_separate y w).1 u.1)
  exact (code_written y _).symm.trans t.2.2

theorem face_odd (z g : Hue) (i : ℕ) : freeFace z g (2*i+5) = g (2*i+5) := by
  simp only [freeFace,if_neg (show ¬ 2*i+5 < 2 by omega),
    if_neg (show placeOf z (placeLevel (2*i+5)) ≠ 2*i+5 by unfold placeOf;omega)]

theorem branch_price (z w : Hue) (n : ℕ) : ¬affordable n (branchList z w) := by
  rintro ⟨f,h⟩
  let a : Album := fun i => freeFace w (dot (2*i+5))
  have b : Injective a := by
    intro i j e
    have c := congrFun e (2*i+5)
    dsimp only [a] at c
    rw [face_odd,face_odd] at c
    by_contra v
    simp [dot,show 2*i+5≠2*j+5 by omega] at c
  apply never_affordable b n
  refine ⟨f,?_⟩
  rintro _ ⟨i,rfl⟩
  exact closure_minimal h (finite_range f).isClosed (branch_face z w (dot (2*i+5)))
end
end Lens

#print axioms Lens.edge_locked
#print axioms Lens.branch_cont
#print axioms Lens.branch_face
#print axioms Lens.branch_locked
#print axioms Lens.branch_allowed
#print axioms Lens.branch_separate
#print axioms Lens.branch_identity
#print axioms Lens.face_odd
#print axioms Lens.branch_price
