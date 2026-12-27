import Climb.Trip
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
open Water Water.Detour Detours Detours.Descent
namespace Climb


variable {f g : Plane → ℝ} {d e b c l B E : ℝ}

theorem min_exists (hf : Continuous f) (h : fits f d B) :
    ∃ e, shortest f B e := by
  obtain ⟨a,h₁,h₂⟩ := minimizer hf ⟨d,fits_iff.mp h⟩
  exact ⟨a,fits_iff.mpr h₁,fun v hv => h₂ v (fits_iff.mp hv)⟩

theorem same_scores (hs : shares f g) (hl : 0 < l) :
    Price.best f l d b ↔ Price.best g l d b := by
  constructor
  · intro h
    obtain ⟨T,ht⟩ := h.1
    exact ((hs l hl d T b).1.mp ⟨ht,h⟩).2
  intro h
  obtain ⟨T,ht⟩ := h.1
  exact ((hs l hl d T b).1.mpr ⟨ht,h⟩).2

theorem len_min (h : fits f d b) : 4 ≤ d := by
  obtain ⟨T,_⟩ := h
  exact len4 T

theorem base_min (hf : Admissible f) (hp : bestPass f = 400) (h : fits f d b) :
    400 ≤ b := by
  have h₁ := Price.minimum hf h
  rw [hp] at h₁
  linarith

/-- Even equality of minimum scores suffices. The bound is on distance in excess
of the direct four kilometres. At zero excess we use compact attainment. -/
theorem extra (hg : Admissible g) (hp : bestPass g = 400)
    (same : ∀ l : ℝ, 0 < l → ∀ e c, Price.best g l e c → ∀ v w, fits f v w → e+l*c ≤ v+l*w)
    (h : fits f d B) (he : 0 < E) :
    ∃ e, shortest g (B+E) e ∧ e ≤ d + (d-4) * (B-400) / E := by
  have h₀ := len_min h
  have comp (l : ℝ) (hl : 0 < l) : ∃ e c, Price.best g l e c ∧ e+l*c ≤ d+l*B := by
    obtain ⟨e,c,hw⟩ := Price.exists_best hg hl
    exact ⟨e,c,hw,same l hl e c hw d B h⟩
  have feasible : ∃ e, fits g e (B+E) := by
    obtain ⟨e,c,hw,hc⟩ := comp ((d+1)/E) (div_pos (by linarith) he)
    have h₁ := len_min hw.1
    have h₂ : c ≤ B+E := by
      apply le_of_mul_le_mul_left _ (div_pos (by linarith : 0 < d+1) he)
      rw [mul_add,div_mul_cancel₀ _ he.ne']
      linarith
    exact ⟨e,fits_iff.mpr ((fits_iff.mp hw.1).bigger h₂)⟩
  obtain ⟨v,hv⟩ := feasible
  obtain ⟨a,ha⟩ := min_exists hg.smooth.continuous hv
  refine ⟨a,ha,?_⟩
  have test (l : ℝ) (hl : 0 < l) (hs : d-4 ≤ l*E) : a ≤ d + l*(B-400) := by
    obtain ⟨e,c,hw,hc⟩ := comp l hl
    have h₁ := len_min hw.1
    have h₂ := base_min hg hp hw.1
    have h₃ : c ≤ B+E := by
      apply le_of_mul_le_mul_left _ hl
      rw [mul_add]
      linarith
    have h₄ := ha.2 e (fits_iff.mpr ((fits_iff.mp hw.1).bigger h₃))
    linarith [mul_le_mul_of_nonneg_left h₂ hl.le]
  rw [mul_div_right_comm]
  rcases h₀.eq_or_lt with h₀'|h₀'
  · subst d
    have hlim : Continuous (fun l : ℝ => 4 + l*(B-400)) := by fun_prop
    have ha' : a ≤ 4 + (0:ℝ)*(B-400) := ge_of_tendsto
      (hlim.continuousAt.continuousWithinAt (s := Ioi (0:ℝ)))
      (eventually_mem_nhdsWithin.mono fun l hl =>
        test l hl (by rw [sub_self]; exact mul_nonneg (le_of_lt hl) he.le))
    simpa using ha'
  exact test _ (div_pos (sub_pos.mpr h₀') he) (by rw [div_mul_cancel₀ _ he.ne'])

theorem slack (hg : Admissible g) (hp : bestPass g = 400)
    (hs : shares f g) (h : fits f d B) (he : 0 < E) :
    ∃ e, shortest g (B+E) e ∧ e ≤ d + (d-4) * (B-400) / E :=
  extra hg hp (fun _ hl _ _ hw => ((same_scores hs hl).mpr hw).2) h he

end Climb
