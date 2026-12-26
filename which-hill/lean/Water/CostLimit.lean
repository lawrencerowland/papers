import Water.Boundary

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.FixedFloor
open Paired Paired.Sard

open Last
open Down

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


variable {f : Plane → ℝ}
open Thread (finiteAt)
open Together (both)

/-- The very same walk must pass all three tests. -/
theorem joint (hf : Admissible f) : paid f 400 400 ↔ both f := by
  constructor
  · rintro ⟨X,Y,hw,_,hv,hb⟩
    exact ⟨X,Y,hw,hb,hv⟩
  rintro ⟨X,Y,hw,hb,hv⟩
  exact ⟨X,Y,hw,Together.dry hf hw hb,hv,hb⟩

/-- The minimum distance exists with every positive allowance, even
at a critical waterline. -/
theorem least_with_slack (hf : Admissible f) (h : finiteAt f a) (hd : 800-bestPass f < d) :
    ∃ r, IsLeast {b | limited f a d b} r := by
  obtain ⟨b,hb,he⟩ := (fixed_floor hf).mpr ⟨h,hd⟩
  obtain ⟨r,hr⟩ := limited_iff.mpr he
  exact shortest hf.smooth.continuous (limited_paid (relax hr le_rfl hb.le le_rfl))

/-- For every specified distance, even if we relax *both* the floor
and the descent by a small enough amount, the shortest walk must
exceed that distance if no finite walk meets the exact bill. -/
theorem length_diverges (hf : Admissible f) (h : finiteAt f a)
    (hn : ¬ paid f a (800-bestPass f)) (R : ℝ) :
    ∃ e > 0, ∀ c ∈ Icc (a-e) a, ∀ b ∈ Ioc (800-bestPass f) (800-bestPass f+e),
      ∃ r > R, IsLeast {z | limited f c b z} r := by
  obtain ⟨e,he,hh⟩ := room_to_spare hf.smooth.continuous
    (show ¬ limited f a (800-bestPass f) R from fun hl => hn (limited_paid hl))
  refine ⟨e,he,?_⟩
  intro c hc b hb
  have hc' : finiteAt f c := by
    obtain ⟨X,Y,hw,hi,hv⟩ := h
    exact ⟨X,Y,hw,fun t ht => hc.2.trans (hi t ht),hv⟩
  obtain ⟨r,hr⟩ := least_with_slack hf hc' hb.1
  exact ⟨r,lt_of_not_ge fun h' => hh (relax hr.1 hc.1 hb.2 h'),hr⟩

/-- The exact, finite walk exists precisely in the bounded case.
No convergence of a chosen sequence of walkers is assumed. -/
theorem price_of_precision (hf : Admissible f) (hs : bestPass f = 400)
    (h : finiteAt f 400) :
    (∀ e > 0, ∃ d < 400+e, paid f 400 d) ∧
    ((∃ R, ∀ e > 0, limited f 400 (400+e) R) ↔ both f) ∧
    (¬ both f → ∀ R, ∃ e > 0, ∀ c ∈ Icc (400-e) 400, ∀ b ∈ Ioc 400 (400+e),
      ∃ r > R, IsLeast {z | limited f c b z} r) := by
  refine ⟨fun _ => almost_exact hf hs h,
    (uniform_distance hf.smooth.continuous).trans (joint hf),?_⟩
  intro hn R
  have he : 800-bestPass f = 400 := by linarith
  have hh : ¬ paid f 400 (800-bestPass f) := by rw [he,joint hf];exact hn
  simpa only [he] using length_diverges hf h hh R

end Water.FixedFloor
