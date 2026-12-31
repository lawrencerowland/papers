import RecoveredBank
import Mathlib.Topology.Baire.LocallyCompactRegular
/-! No sequence of continuous guesses which settles correctly on both classes of finitely altered records can settle on every record. Oscillation is generic outside the promise. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable [Layout] {A B : Bank} {i j n k m a b : ℕ} {q : Address}
variable {R : Bank → Word} {x y u : Word} {v : Bool} {L : Address → ℕ → ℕ} {f s : ℕ → ℕ}


theorem finite_edit (x y : Word) (k : ℕ) (h : ∀ n ≥ k, y n = x n) : belowHalf y x := by
  refine ⟨2,by decide,4*k,fun n d => ?_⟩
  have w : mistakes y x n ≤ k := by
    clear d
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      by_cases b : k ≤ n
      · rw [mistakes,if_pos (h n b),Nat.add_zero]
        exact ih
      exact (at_most_all _ _ _).trans (by omega)
  omega

theorem dense_edits (x : Word) : Dense {y | belowHalf y x} := by
  apply dense_iff_inter_open.mpr
  rintro U o ⟨y,h⟩
  obtain ⟨_,⟨z,k,rfl⟩,b,c⟩ := (PiNat.isTopologicalBasis_cylinders
    (fun _ => Bool)).mem_nhds_iff.mp (o.mem_nhds h)
  let w := fun i => if i < k then y i else x i
  refine ⟨w,c ?_,finite_edit x w k (fun i l => if_neg (not_lt.mpr l))⟩
  rw [← PiNat.mem_cylinder_iff_eq.mp b]
  exact fun _ e => if_pos e

theorem votes_oscillate {p : ℕ → Word → Bool}
    (c : ∀ n, Continuous (p n))
    (e : ∀ v, ∃ x, ∀ y, belowHalf y x → ∃ k, ∀ n ≥ k, p n y = v) :
    ∃ G : Set Word, Dense G ∧ IsGδ G ∧ ∀ y ∈ G, ∀ v n, ∃ k ≥ n, p k y = v := by
  let B (i : Bool × ℕ) := ⋃ k ≥ i.2, (p k) ⁻¹' {i.1}
  have o (i) : IsOpen (B i) := isOpen_iUnion fun k => isOpen_iUnion fun _ =>
    (isOpen_discrete ({i.1} : Set Bool)).preimage (c k)
  have d (i) : Dense (B i) := by
    obtain ⟨x,b⟩ := e i.1
    apply (dense_edits x).mono
    intro y h
    obtain ⟨n,a⟩ := b y h
    exact mem_iUnion₂.mpr ⟨_,le_max_left i.2 n,a _ (le_max_right i.2 n)⟩
  refine ⟨⋂ i, B i,dense_iInter_of_isOpen o d,IsGδ.iInter fun i => (o i).isGδ,
    fun y h v n => ?_⟩
  obtain ⟨k,a,u⟩ := mem_iUnion₂.mp (mem_iInter.mp h (v,n))
  exact ⟨k,a,u⟩

theorem one_bit_oscillates {p : ℕ → Word → Bool}
    (c : ∀ n, Continuous (p n)) (q : Address)
    (e : ∀ A y, belowHalf y (R A) → ∃ k, ∀ n ≥ k, p n y = answerAt A q) :
    ∃ G : Set Word, Dense G ∧ IsGδ G ∧ ∀ y ∈ G, ∀ v n, ∃ k ≥ n, p k y = v := by
  apply votes_oscillate c
  exact fun v => ⟨R (fun _ _ _ => v),e _⟩
end
end Lens

#print axioms Lens.finite_edit
#print axioms Lens.dense_edits
#print axioms Lens.votes_oscillate
#print axioms Lens.one_bit_oscillates
