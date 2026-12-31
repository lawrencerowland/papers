import EventualRecovery
/-! A strictly smaller fraction than one half at every sufficiently late prefix is too weak. Two error patterns can give exactly the same record and opposite answers at the one predetermined lit mark. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {A B : Bank} {i j n k m a b : ℕ} {q : Address}
variable {Y : Type} {R : Bank → ℕ → Y} {y x u : ℕ → Y}
variable {f s : ℕ → ℕ} {D : ℕ → Address}


def alternate (x y : ℕ → Y) (n : ℕ) := if n % 2 = 0 then x n else y n

theorem first_pair (a : x 0 = y 0) (b : x 1 = y 1) :
    mistakes (alternate x y) x 2 = 0 ∧ mistakes (alternate x y) y 2 = 0 := by
  simp [mistakes,alternate,a,b]

theorem alternating_two (x y : ℕ → Y) (n : ℕ) :
    mistakes (alternate x y) x (n+2) ≤ mistakes (alternate x y) x n + 1 ∧
    mistakes (alternate x y) y (n+2) ≤ mistakes (alternate x y) y n + 1 := by
  simp only [mistakes,alternate]
  by_cases h : n%2 = 0
  · simp only [if_pos h,if_neg (show (n+1)%2 ≠ 0 by omega),if_true]
    split_ifs <;> omega
  simp only [if_neg h,if_pos (show (n+1)%2 = 0 by omega),if_true]
  split_ifs <;> omega

theorem two_confusions (a : x 0 = y 0) (b : x 1 = y 1) :
    barelyBelow (alternate x y) x ∧ barelyBelow (alternate x y) y := by
  have r (n : ℕ) : mistakes (alternate x y) x (2*n+2) ≤ n ∧
      mistakes (alternate x y) y (2*n+2) ≤ n := by
    induction n with
    | zero =>
      obtain ⟨p,q⟩ := first_pair a b
      exact ⟨p.le,q.le⟩
    | succ n ih =>
      obtain ⟨p,q⟩ := alternating_two x y (2*n+2)
      rw [Nat.mul_succ]
      exact ⟨p.trans (Nat.succ_le_succ ih.1),q.trans (Nat.succ_le_succ ih.2)⟩
  have w (n) (d : 2 ≤ n) :
      2*mistakes (alternate x y) x n < n ∧ 2*mistakes (alternate x y) y n < n := by
    let i := (n-2)/2
    obtain ⟨p,q⟩ := r i
    have e : n = 2*i+2 ∨ n = 2*i+2+1 := by dsimp only [i];omega
    rcases e with e|e
    · rw [e];omega
    rw [e]
    constructor <;> rw [mistakes] <;> split <;> omega
  exact ⟨⟨2,fun n d => (w n d).1⟩,⟨2,fun n d => (w n d).2⟩⟩

theorem two_untouched (h : oneAtOnce R) :
    ∃ B ≠ allGraph, R allGraph 0 = R B 0 ∧ R allGraph 1 = R B 1 := by
  obtain ⟨q,d⟩ := h 0
  obtain ⟨p,e⟩ := h 1
  let v : Address := (q.1+p.1+1,0,0)
  have a : q ≠ v := fun g => by have k := congrArg Prod.fst g;dsimp only [v] at k;omega
  have b : p ≠ v := fun g => by have k := congrArg Prod.fst g;dsimp only [v] at k;omega
  exact ⟨_,excepts v,d _ _ (by simp [answerAt,exceptAt,allGraph,a]),
    e _ _ (by simp [answerAt,exceptAt,allGraph,b])⟩

theorem no_margin :
    ∃ y ∈ torch, ∀ {Y : Type} (R : Bank → ℕ → Y), oneAtOnce R →
      ∃ (B : Bank) (u : ℕ → Y), barelyBelow u (R allGraph) ∧ barelyBelow u (R B) ∧
        Chorus.carries nextBit (beginTape allGraph) {y} ∧
        ¬ Chorus.carries nextBit (beginTape B) {y} := by
  obtain ⟨y,p,j⟩ := exact_mark
  refine ⟨y,p,fun R h => ?_⟩
  obtain ⟨B,d,e,g⟩ := two_untouched h
  have c := two_confusions (x:=R allGraph) (y:=R B) e g
  exact ⟨B,_,c.1,c.2,(j _).mpr rfl,fun q => d ((j B).mp q)⟩
end
end Lens

#print axioms Lens.first_pair
#print axioms Lens.alternating_two
#print axioms Lens.two_confusions
#print axioms Lens.two_untouched
#print axioms Lens.no_margin
