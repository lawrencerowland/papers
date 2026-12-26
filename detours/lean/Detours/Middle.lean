import Detours.Eye

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour


namespace Eye

variable {K : Type} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    {T : Scene K} {E h : ℝ} {i j : K}

theorem below (T : Scene K) (E : ℝ) (k : K) : ray T E k ≤ horizon T E := by
  obtain ⟨i,hi⟩ := exists_source T E
  rw [wins hi]
  exact hi k

theorem reaches (h : ray T E i = horizon T E) : source T E i :=
  fun k => (below T E k).trans_eq h.symm

omit [CompactSpace K] [Nonempty K] in
theorem round_trip (T : Scene K) (E h : ℝ) (k : K) :
    ray T (E-h) k + ray T (E+h) k = 2 * ray T E k := by
  unfold ray
  ring

theorem midpoint (T : Scene K) (E h : ℝ) :
    2*horizon T E ≤ horizon T (E-h) + horizon T (E+h) := by
  obtain ⟨i,hi⟩ := exists_source T E
  rw [wins hi,← round_trip T E h i]
  exact add_le_add (below T _ i) (below T _ i)

/-- In the noiseless model, agreement of the middle observation with
the average is equivalent to persistence of a common source. -/
theorem third (T : Scene K) (E h : ℝ) :
    2*horizon T E = horizon T (E-h) + horizon T (E+h) ↔
      ∃ k, source T (E-h) k ∧ source T E k ∧ source T (E+h) k := by
  constructor
  · intro he
    obtain ⟨k,hk⟩ := exists_source T E
    rw [wins hk,← round_trip T E h k] at he
    have hl := below T (E-h) k
    have hr := below T (E+h) k
    exact ⟨k,reaches (by linarith),hk,reaches (by linarith)⟩
  rintro ⟨k,hl,hk,hr⟩
  rw [wins hl,wins hk,wins hr,round_trip]

def virtualRange (T : Scene K) (E h : ℝ) :=
  (2*h)/(horizon T (E-h)-horizon T (E+h))

def predicted (T : Scene K) (E h : ℝ) :=
  (E-h)+virtualRange T E h * horizon T (E-h)

theorem positive (T : Scene K) (E : ℝ) (hh : 0 < h) :
    0 < virtualRange T E h := by
  obtain ⟨_,hi⟩ := exists_source T (E-h)
  obtain ⟨_,hj⟩ := exists_source T (E+h)
  exact div_pos (by positivity) (range_bracket (by linarith : E-h < E+h) hi hj).1

theorem predicted_eq (T : Scene K) (E : ℝ) (hh : 0 < h) :
    predicted T E h = E + virtualRange T E h *
      ((horizon T (E-h)+horizon T (E+h))/2) := by
  have hd := (positive T E hh)
  have he : virtualRange T E h * (horizon T (E-h)-horizon T (E+h)) = 2*h := by
    unfold virtualRange at *
    exact div_mul_cancel₀ _ (by intro he;rw [he,div_zero] at hd;exact lt_irrefl _ hd)
  unfold predicted
  linarith

theorem missing (hh : 0 < h)
    (hs : 2*horizon T E < horizon T (E-h) + horizon T (E+h)) :
    ∀ k, T.r k = virtualRange T E h → T.z k < predicted T E h := by
  intro k hk
  have hi := (div_le_iff₀ (T.positive k)).mp (below T E k)
  rw [hk] at hi
  rw [predicted_eq T E hh]
  linarith [mul_lt_mul_of_pos_left hs (positive T E hh)]

omit [CompactSpace K] [Nonempty K] in
theorem split (hh : 0 < h)
    (h₁ : source T (E-h) i) (h₂ : source T E i)
    (h₃ : source T E j) (h₄ : source T (E+h) j) (hr : T.r i < T.r j) :
    2*horizon T E < horizon T (E-h) + horizon T (E+h) ∧
    virtualRange T E h = 2/(1/T.r i + 1/T.r j) := by
  have ha : horizon T (E-h) = horizon T E + h / T.r i := by
    rw [wins h₁,wins h₂];unfold ray;ring
  have hb : horizon T (E+h) = horizon T E - h / T.r j := by
    rw [wins h₄,wins h₃];unfold ray;ring
  have hip := T.positive i
  have hjp := T.positive j
  refine ⟨by linarith [div_lt_div_of_pos_left hh hip hr],?_⟩
  rw [virtualRange,ha,hb,
    show horizon T E + h/T.r i - (horizon T E - h/T.r j) =
      h*(1/T.r i + 1/T.r j) by ring, mul_comm 2 h]
  exact mul_div_mul_left _ _ hh.ne'

end Eye
end Detours
