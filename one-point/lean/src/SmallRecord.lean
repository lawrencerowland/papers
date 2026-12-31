import NearLinear
import RightExtension
/-! Both colours satisfy the right-ideal test in a uniformly recurrent word of complexity n^(1+o(1)). The ones fail the return test. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
universe u
variable {w : Word} {t n : ℕ}

theorem strong_hits (a : Inside.Strong (positiveDates (days w))) (l : 0 < t) :
    ∃ i, w (t*i) = true := by
  obtain ⟨L,_,b⟩ := Inside.choose_minimal (show Inside.leftIdeal univ from
    ⟨univ_nonempty,fun _ _ _ => mem_univ _⟩)
  obtain ⟨p,_,e,v⟩ := a _ b
  obtain ⟨m,⟨i,g⟩,_,h⟩ := ((Inside.divisibility e l).and (show ∀ᶠ n : ℕ+ in p,
    0 < n.val ∧ w n.val = true from v)).exists
  exact ⟨i,g ▸ h⟩

theorem strong_aperiodic (a : Inside.Strong (positiveDates (days w))) (b : w 0 = false)
    (v : 0 < t) (h : ∀ j, w (t+j) = w j) : False := by
  obtain ⟨i,l⟩ := strong_hits a v
  have g : ∀ i : ℕ, w (t*i) = false := by
    intro j
    induction j with
    | zero => simpa using b
    | succ j ih => rw [Nat.mul_succ,Nat.add_comm,h,ih]
  exact Bool.false_ne_true ((g i).symm.trans l)

theorem at_least_linear (a : Inside.Strong (positiveDates (days w))) (b : w 0 = false)
    (h : Uniform w) (n : ℕ) : n < numberSeen w n := by
  induction n with
  | zero => exact Fintype.card_pos_iff.mpr ⟨stripAt w 0 0⟩
  | succ n ih =>
    have e : numberSeen w n < numberSeen w (n+1) := by
      by_contra! u
      obtain ⟨i,v,g⟩ := period_found h u
      exact strong_aperiodic a b v g
    omega

theorem small_record :
    ∃ w : Word, Uniform w ∧ w 0 = false ∧ Inside.RightSide.hyper (positiveDates (days w)) ∧
      (days w)ᶜ ∈ central ∧ days w ∉ central ∧
      ¬Inside.RightSide.veryStrong.{u} (positiveDates (days w)) ∧
      ¬Inside.RightSide.via_f (positiveDates (days w)) ∧ (∀ n, n < numberSeen w n) ∧
      ∀ d : ℕ, 0 < d → ∀ n ≥ 2^(7*d*(7*d)), (numberSeen w n)^d ≤ n^(d+1) := by
  have z : days pinWord ∉ central := pin_days.symm ▸ fails_diary
  have g : Inside.Strong (positiveDates (days pinWord)) := by rw [pin_days]; exact strong_diary
  exact ⟨pinWord,pin_recur,pin_start,both_colours.1,colour_zero,z,
    fun v => z (closure_to_returns v),fun v => z ((algebraic_equiv _).mp v),
    at_least_linear g pin_start pin_recur,fun _ h _ a => low_growth h a⟩
end
end Lens

#print axioms Lens.strong_hits
#print axioms Lens.strong_aperiodic
#print axioms Lens.at_least_linear
#print axioms Lens.small_record
