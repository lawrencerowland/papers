import Grooves.Shrinking
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

open Route
variable {N : Ruler} {f g : ℕ → Plane → ℝ}

/-- The limiting answer at fixed budgets. The order of quantifiers matters. -/
def reply (N : Ruler) (d b : ℝ) :=
  400 ≤ b ∧ (N.step P Q < d ∨ (N.step P Q = d ∧ Flat N))

theorem answers (hs : ∀ n, Stage n (f n) (g n)) (N : Ruler) (d b : ℝ) :
    ∀ᶠ n in atTop, fitsR N (f n) d b ↔ reply N d b := by
  rcases lt_trichotomy (N.step P Q) d with h|h|h
  · filter_upwards [gap_small (sub_pos.mpr h)] with n hn
    exact ⟨fun hf => ⟨answer_floor (hs n) hf,Or.inl h⟩,
      fun ha => wait_until ((hs n).near N) (by linarith) ha.1⟩
  · subst d
    by_cases hn : Flat N
    · filter_upwards [flat_tail hs hn] with n ha
      simp only [ha,reply,le_refl,true_and,lt_self_iff_false,hn,or_true,and_true]
    obtain ⟨k,hk⟩ := exists_nat_gt b
    filter_upwards [eventually_ge_atTop k] with n ha
    have hz : (k:ℝ) ≤ n := by exact_mod_cast ha
    constructor
    · intro hf
      exfalso
      linarith [(hs n).large N,direct_shared hn (hs n).matched hf N]
    simp [reply,hn]
  filter_upwards with n
  exact ⟨fun hf => (h.not_ge (fits_distance hf)).elim,fun ha =>
    (ha.2.elim (fun ht => h.not_ge ht.le) (fun he => h.ne he.1.symm)).elim⟩

theorem not_a_record (hn : ¬ Flat N) (u : Plane → ℝ) (hu : Admissible u) :
    ¬ ∀ d b, fitsR N u d b ↔ reply N d b := by
  intro h
  obtain ⟨b,hb⟩ := direct_budget N hu
  have hh := (h _ _).mp hb
  simp [reply,hn] at hh

theorem finite_answers (hs : ∀ n, Stage n (f n) (g n)) (S : Set (Ruler × ℝ × ℝ))
    (hS : S.Finite) : ∀ᶠ n in atTop, ∀ q ∈ S,
    fitsR q.1 (f n) q.2.1 q.2.2 ↔ reply q.1 q.2.1 q.2.2 :=
  (Filter.eventually_all_finite hS).mpr (fun _ _ => answers hs _ _ _)

theorem sequence_example :
    ∃ (h : Plane → ℝ) (f g : ℕ → Plane → ℝ),
      Admissible h ∧ bestPass h = 400 ∧
      (∀ N, price N h h = 400) ∧
      (∀ N d b, fitsR N h d b ↔ N.step P Q ≤ d ∧ 400 ≤ b) ∧
      (∀ n, Matched (f n) (g n) ∧
        (∀ p, h p-f n p ∈ Icc 0 (gap n) ∧ h p-g n p ∈ Icc 0 (gap n)) ∧
        (∀ R : Ruler, 400+(n:ℝ) < price R (f n) (g n) ∧
          fitsR R (f n) (R.step P Q+gap n) 400) ∧
        ∀ d b, fitsR coordinate (f n) d b ↔ fitsR coordinate h d b) ∧
      (∀ N : Ruler, Flat N → ∀ᶠ n in atTop, ∀ d b, fitsR N (f n) d b ↔ fitsR N h d b) ∧
      ∀ S : Set (Ruler × ℝ × ℝ), S.Finite → ∀ᶠ n in atTop, ∀ q ∈ S,
        fitsR q.1 (f n) q.2.1 q.2.2 ↔ reply q.1 q.2.1 q.2.2 := by
  choose f g hs using stages
  refine ⟨Tilt.back,f,g,Tilt.back_ok,Tilt.back_pass,Tilt.back_price,Tilt.plain_record,?_,?_,
    finite_answers hs⟩
  · intro n
    exact ⟨(hs n).matched,(hs n).tube,fun R => ⟨(hs n).large R,(hs n).near R⟩,
      fun d b => (grid_record (hs n) d b).trans (Tilt.plain_record _ d b).symm⟩
  intro N hn
  filter_upwards [flat_tail hs hn] with n hv
  exact fun d b => (hv d b).trans (Tilt.plain_record _ d b).symm

end Sharp
end Grooves
