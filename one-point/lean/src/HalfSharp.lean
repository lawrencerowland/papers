import SharpRow
/-! The factor two is optimal for every positive integer. All lit plans contain one fixed set and the grid width of the word is exactly twice its size. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {G : Type} [AddCommGroup G] [Fintype G] {D : Reader (Bool × G)} {a b : G} {n : ℕ}

def exactCost (w : Word) (n : ℕ) :=
  Uniform w ∧ w 0 = false ∧ gridWidth w (2*n) ∧ (∀ d, gridWidth w d → 2*n ≤ d) ∧
  ∃ s : Finset (Orbit.Phase w), s.card = n ∧ ↑s ⊆ onLamp w ∧
    irredundant Orbit.step (Orbit.start w) ↑s ∧
    ∀ K ⊆ onLamp w, Chorus.carries Orbit.step (Orbit.start w) K → ↑s ⊆ K

theorem forced_line_set (h : fullAlphabet D (matrixMoves across))
    {K : Set (Orbit.Phase (twoRowStart D))}
    (u : K ⊆ onLamp (twoRowStart D))
    (v : Chorus.carries Orbit.step (Orbit.start (twoRowStart D)) K) :
    range (otherLine D) ⊆ Subtype.val '' K := by
  rcases (only_choices h _).mp ⟨K,v,Subset.rfl⟩ with b|t
  · obtain ⟨y,r,l⟩ := b
    have e := congrFun l 0
    have q : y.val 0 = true := u r
    rw [q,(two_rows_begin D).1] at e
    contradiction
  exact t

theorem half_exact (h : fullAlphabet D (matrixMoves across)) :
    exactCost (twoRowStart D) (Fintype.card G) := by
  have r : Uniform (twoRowStart D) := matrix_uniform h _ _
  have z := (two_rows_begin D).1
  have b : gridWidth (twoRowStart D) (2*Fintype.card G) := by
    have e : gridWidth (twoRowStart D) (Fintype.card (Bool × G)) :=
      reader_width (identity_first h.1 _) onlyDark
    rwa [Fintype.card_prod,Fintype.card_bool] at e
  obtain ⟨K,q,e⟩ := other_minimal h
  have f := (grid_finite b).subset (minimal_on_powers q)
  let s := f.toFinset
  have a : (↑s : Set _) = K := f.coe_toFinset
  have l : K ⊆ onLamp (twoRowStart D) := by
    intro y t
    obtain ⟨i,v⟩ := e.subset (mem_image_of_mem _ t)
    exact (congrFun v 0).symm.trans ((two_rows_begin D).2 i)
  have y : s.image Subtype.val = Finset.univ.image (otherLine D) := by
    apply Finset.coe_injective
    rw [Finset.coe_image,Finset.coe_image,a,e,Finset.coe_univ,image_univ]
  have c : s.card = Fintype.card G := by
    have j := congrArg Finset.card y
    rw [Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_image_of_injective _ (other_injective h),Finset.card_univ] at j
    exact j
  refine ⟨r,z,b,fun d g => ?_,s,c,a.subset.trans l,a.symm ▸ q,fun J u v => ?_⟩
  · have t : Orbit.start (twoRowStart D) ∉ s :=
      fun w => Bool.false_ne_true (z.symm.trans (l (a.subset w)))
    rw [←c]
    exact twice_cost g r t (a.symm ▸ q)
  intro y t
  obtain ⟨x,d,w⟩ := forced_line_set h u v (e.subset (mem_image_of_mem _ (a.subset t)))
  exact (Subtype.ext w : x = y) ▸ d

theorem every_half (n : ℕ) [NeZero n] :
    ∃ (b : ℕ) (l : 1 < b) (A : ℕ → Bool × ZMod n → Bool × ZMod n),
      A 0 = id ∧ exactCost (twoRowStart (normalReader l A)) n := by
  obtain ⟨b,l,A,d,h⟩ := make_matrix (across (G:=ZMod n)) false
  exact ⟨b,l,A,d,by simpa only [ZMod.card] using half_exact h⟩
end
end Lens

#print axioms Lens.forced_line_set
#print axioms Lens.half_exact
#print axioms Lens.every_half
