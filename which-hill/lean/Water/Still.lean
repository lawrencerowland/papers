import Water.Jets

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Movie
open Paired Paired.Sard

open Last SixCases LocalView Metric

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


/-! One fixed movie defeats every such instrument. Even the interval
of invisible motion can be chosen before specifying a walking answer. -/

theorem held (A : Finset ℝ) (hd : 0 < d) :
    ∃ r ∈ Ioo (0:ℝ) d, ∀ t ∈ Ioo (0:ℝ) r, ∀ x ∈ A, transect (film t) (film 0) x := by
  obtain ⟨r,hr,ht,h⟩ := choose_radius A hd
  refine ⟨r,⟨hr,by linarith⟩,fun t ht x hx => ?_⟩
  rw [plays ht.1,initial]
  rcases h _ hx with hh|hh
  · exact left_view _ _ hh
  exact right_view ht.1 _ (by linarith [ht.2])

theorem whole_film :
    ContDiff ℝ ∞ (fun p : Domain => film p.1 p.2) ∧
    (∀ t, faithful (film t)) ∧
    (∀ b > (0:ℝ), ∀ C F D J : Prop, possible C F D J ↔
      ∃ t ∈ Ioo (0:ℝ) b, answers (film t) C F D J) ∧
    ∀ (A : Finset ℝ) (k : ℕ) (d : ℝ), 0 < d →
      ∃ b ∈ Ioo (0:ℝ) d, ∀ t ∈ Ioo (0:ℝ) b,
        near k d (film t) (film 0) ∧ ∀ x ∈ A, transect (film t) (film 0) x := by
  refine ⟨in_motion,only_time,fun _ h => six_close h,fun A k d hd => ?_⟩
  obtain ⟨b,hb,hh⟩ := from_smooth (G := film) in_motion k hd
  obtain ⟨r,hr,he⟩ := held A (lt_min hb hd)
  exact ⟨r,⟨hr.1,(lt_min_iff.mp hr.2).2⟩,fun t ht =>
    ⟨hh t ⟨ht.1,ht.2.trans (lt_min_iff.mp hr.2).1⟩,he t ht⟩⟩

theorem survey {State Out : Type} (M : Instrument State Out)
    {n k : ℕ} {s : State} {o : Out}
    (stopped : run M (film 0) n s = some o) (hd : 0 < d) :
    ∃ b ∈ Ioo (0:ℝ) d,
      (∀ t ∈ Ioo (0:ℝ) b, faithful (film t) ∧ near k d (film t) (film 0) ∧
        run M (film t) n s = some o) ∧
      ∀ C F D J : Prop, possible C F D J ↔
        ∃ t ∈ Ioo (0:ℝ) b, answers (film t) C F D J := by
  obtain ⟨A,ha⟩ := tested M n s
  obtain ⟨b,hb,hh⟩ := whole_film.2.2.2 A k d hd
  refine ⟨b,hb,fun t ht => ⟨only_time t,(hh _ ht).1,?_⟩,six_close hb.1⟩
  rw [initial] at stopped
  have he := (hh t ht).2
  rw [initial] at he
  exact (ha _ he).trans stopped

end Water.Movie
