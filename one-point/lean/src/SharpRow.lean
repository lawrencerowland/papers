import MatrixWords
import HalfGrid
/-! Two rows of the same size. The start is the sole dark state. The only minimal lit plan is the entire other row. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {G : Type} [AddCommGroup G] [Finite G] {D : Reader (Bool × G)} {a b : G} {n : ℕ}

def across (j : G) (i : Bool) := if i then j else 0
def onlyDark (x : Bool × G) : Bool := decide (x ≠ (false,0))
def twoRowStart (D : Reader (Bool × G)) := readerWord D (false,0) onlyDark
def otherLine (D : Reader (Bool × G)) (a : G) := readerWord D (true,a) onlyDark

theorem two_rows_begin (D : Reader (Bool × G)) :
    twoRowStart D 0 = false ∧ ∀ a, otherLine D a 0 = true := by
  simp [twoRowStart,otherLine,readerWord,pass,D.nil,onlyDark]

theorem other_injective (h : fullAlphabet D (matrixMoves across)) :
    Injective (otherLine D) := by
  intro a b g
  obtain ⟨i,_,v,e⟩ := h.2.2 (rectMap across false (-a) 0) ⟨_,_,_,rfl⟩
  have y := congrFun g i
  change onlyDark (pass D (true,a) i) = onlyDark (pass D (true,b) i) at y
  rw [letter_state h.1 _ v,letter_state h.1 _ v,e] at y
  by_contra d
  have z : -a + b ≠ 0 := by
    rw [add_comm,←sub_eq_add_neg]
    exact sub_ne_zero.mpr (Ne.symm d)
  simp [onlyDark,rectMap,across,z] at y

theorem only_choices (h : fullAlphabet D (matrixMoves across)) (H : Set Word) :
    acceptsWords (twoRowStart D) H ↔ twoRowStart D ∈ H ∨ range (otherLine D) ⊆ H := by
  rw [twoRowStart,matrix_rows (u:=false) h (fun _ => rfl)]
  constructor
  · rintro ⟨i,u⟩
    cases i
    · exact Or.inl (u 0)
    exact Or.inr (range_subset_iff.mpr u)
  rintro (a|b)
  · exact ⟨false,fun _ => a⟩
  exact ⟨true,fun j => b (mem_range_self _)⟩

theorem other_minimal (h : fullAlphabet D (matrixMoves across)) :
    ∃ K : Set (Orbit.Phase (twoRowStart D)),
      irredundant Orbit.step (Orbit.start (twoRowStart D)) K ∧
      Subtype.val '' K = range (otherLine D) := by
  apply (minimum_words _ _).mpr
  refine ⟨(only_choices h _).mpr (Or.inr Subset.rfl),fun H u y => Subset.antisymm u ?_⟩
  rcases (only_choices h H).mp y with t|g
  · obtain ⟨a,l⟩ := u t
    have b := congrFun l 0
    rw [(two_rows_begin D).1,(two_rows_begin D).2] at b
    contradiction
  exact g
end
end Lens

#print axioms Lens.two_rows_begin
#print axioms Lens.other_injective
#print axioms Lens.only_choices
#print axioms Lens.other_minimal
