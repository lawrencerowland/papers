import Water.Test

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Scan
open Paired Paired.Sard Paired.Layout

/-! Equality of all line totals in any infinite set of directions,
even an arbitrarily narrow sequence, determines the terrain.
On a square this needs only continuity up to the boundary. -/

variable {f g : Plane → ℝ} {D : Set ℝ} {z : Plane}

theorem dist_sq_le (z w : Plane) : dist w z ^ 2 ≤ sqdist z w := by
  rw [sqdist,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  rcases max_choice |w.1-z.1| |w.2-z.2| with h|h
  · rw [h,sq_abs];linarith [sq_nonneg (w.2-z.2)]
  rw [h,sq_abs];linarith [sq_nonneg (w.1-z.1)]

theorem sqdist_pos (z w : Plane) : 0 ≤ sqdist z w := (sq_nonneg _).trans (dist_sq_le z w)

theorem quadratic_majorant (hf : Continuous f) (hz : z ∈ frame) {A : ℝ} (ha : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w ∈ frame, f z - A ≤ f w + K*sqdist z w := by
  obtain ⟨B,hB⟩ := frame_compact.exists_bound_of_continuousOn hf.continuousOn
  have hpos : 0 ≤ B := (norm_nonneg (f z)).trans (hB z hz)
  obtain ⟨r,hr,hnear⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := z)) A ha
  let K := 2*B/r^2
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨K,hk,?_⟩
  intro w hw
  rcases lt_or_ge (dist w z) r with hh|hh
  · have hd := hnear hh
    rw [Real.dist_eq,abs_lt] at hd
    linarith [mul_nonneg hk (sqdist_pos z w)]
  have hz' := hB z hz
  have hw' := hB w hw
  rw [Real.norm_eq_abs,abs_le] at hz' hw'
  have hl : r^2 ≤ sqdist z w :=
    (pow_le_pow_left₀ hr.le hh 2).trans (dist_sq_le z w)
  have hkr : K*r^2 = 2*B := div_mul_cancel₀ _ (by positivity)
  linarith [mul_le_mul_of_nonneg_left hl hk]

theorem windows_determine (hf : Continuous f) (hz : z ∈ frame)
    (he : ∀ k, ∫ w in frame, window z k w * f w = 0) : f z ≤ 0 := by
  by_contra! hpos
  obtain ⟨K,hK,hm⟩ := quadratic_majorant hf hz (half_pos hpos)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2048*π*K/f z) (by norm_num : (1:ℝ)<4)
  rw [div_lt_iff₀ hpos] at hk
  have hh := weighted_bound hf hz hK hm (he k)
  have hu : f z / 2 ≤ 64*π*K*(width k)^2 := by linarith
  have hr := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (4:ℝ)^k)
  linarith [congrArg (fun t : ℝ => 64*π*K*t) (width_sq k)]

theorem totals_le (hf : Continuous f) (hg : Continuous g) (hd : D.Infinite)
    (he : ∀ p ∈ D, ∀ b, total f p b = total g p b) (hz : z ∈ frame) : f z ≤ g z := by
  apply sub_nonpos.mp
  exact windows_determine (hf.sub hg) hz (fun _ =>
    read_window hf hg (fun i j _ => every_moment hf hg hd he i j) _)

/-- A family of all parallel chord means in each of infinitely many
directions. Lengths of chords are known, so this uses the totals. -/
theorem recovery (hf : Continuous f) (hg : Continuous g) (hd : D.Infinite)
    (he : ∀ p ∈ D, ∀ b, total f p b = total g p b) : EqOn f g frame :=
  fun _ hz => (totals_le hf hg hd he hz).antisymm
    (totals_le hg hf hd (fun p hp b => (he p hp b).symm) hz)

theorem histograms (hf : Continuous f) (hg : Continuous g) (hd : D.Infinite)
    (he : ∀ p ∈ D, ∀ b, traceLaw f p b = traceLaw g p b) : EqOn f g frame :=
  recovery hf hg hd fun p hp b => from_law hf hg (he p hp b)

theorem pass_fixed (hf : Admissible f) (hg : Admissible g) (hd : D.Infinite)
    (he : ∀ p ∈ D, ∀ b, total f p b = total g p b) : bestPass f = bestPass g := by
  have hh := recovery hf.smooth.continuous hg.smooth.continuous hd he
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (stable hf hg (fun z hz => by rw [hh hz];simp)))

end Water.Scan
