import Climb.Optimum
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
open Water Water.Detour Detours
open Detours.Descent (fits Can fits_iff Account)
namespace Climb.Map


variable {x y u v d a b s t c r M η : ℝ} {f g : Plane → ℝ} {k : ℕ} {i j : Bool}
variable {N : Ruler} {p q z : Plane}

/-- A price comparison for any set of feasible times and allowances.
It needs neither convexity nor a map, nor even attainment of the price optimum. -/
theorem compare {F : ℝ → ℝ → Prop} {L A E : ℝ} (h₀ : L ≤ d)
    (lower : ∀ e c, F e c → L ≤ e ∧ A ≤ c)
    (raise : ∀ e c c', F e c → c ≤ c' → F e c')
    (attain : ∀ e c, F e c → ∃ a, F a c ∧ ∀ v, F v c → a ≤ v)
    (test : ∀ l : ℝ, 0 < l → ∃ e c, F e c ∧ e+l*c ≤ d+l*b) (he : 0 < E) :
    ∃ a, (F a (b+E) ∧ ∀ v, F v (b+E) → a ≤ v) ∧ a ≤ d + (d-L)*(b-A)/E := by
  have below (l : ℝ) (hl : 0 < l) (hs : d-L ≤ l*E) :
      ∃ e, F e (b+E) ∧ e ≤ d + l*(b-A) := by
    obtain ⟨e,c,hf,hc⟩ := test l hl
    obtain ⟨h₁,h₂⟩ := lower _ _ hf
    have h₃ : c ≤ b+E := by
      apply le_of_mul_le_mul_left _ hl
      rw [mul_add]
      linarith
    exact ⟨e,raise _ _ _ hf h₃,by linarith [mul_le_mul_of_nonneg_left h₂ hl.le]⟩
  obtain ⟨v,hv,_⟩ := below ((d-L+1)/E) (div_pos (by linarith) he)
    (by rw [div_mul_cancel₀ _ he.ne'];linarith)
  obtain ⟨a,ha,hm⟩ := attain _ _ hv
  refine ⟨a,⟨ha,hm⟩,?_⟩
  have hh (l : ℝ) (hl : 0 < l) (hs : d-L ≤ l*E) : a ≤ d + l*(b-A) := by
    obtain ⟨e,hf,hu⟩ := below l hl hs
    exact (hm _ hf).trans hu
  rw [mul_div_right_comm]
  rcases h₀.eq_or_lt with heq|hlt
  · subst d
    have hlim : Continuous (fun l : ℝ => L + l*(b-A)) := by fun_prop
    have ha' : a ≤ L + (0:ℝ)*(b-A) := ge_of_tendsto
      (hlim.continuousAt.continuousWithinAt (s := Ioi (0:ℝ)))
      (eventually_mem_nhdsWithin.mono fun l hl =>
        hh l hl (by rw [sub_self]; exact mul_nonneg (le_of_lt hl) he.le))
    simpa using ha'
  exact hh _ (div_pos (sub_pos.mpr hlt) he) (by rw [div_mul_cancel₀ _ he.ne'])

theorem direct_distance (h : fitsR N f d b) : 2*N.diag ≤ d := by
  obtain ⟨T,_⟩ := h
  have hc := T.speed 0 d T.nonneg
  rw [T.start,T.stop,sub_zero] at hc
  change N.norm (-1-1) (-1-1) ≤ d at hc
  rwa [N.along,show |(-1:ℝ)-1|=2 by norm_num] at hc

theorem extraR (hg : Admissible g) (hp : bestPass g = 400)
    (same : ∀ l : ℝ, 0 < l → ∀ e c, bestR N g l e c →
      ∀ v w, fitsR N f v w → e+l*c ≤ v+l*w) (h : fitsR N f d b) {E : ℝ} (he : 0 < E) :
    ∃ e, shortestR N g (b+E) e ∧ e ≤ d + (d-2*N.diag)*(b-400)/E := by
  apply compare (F := fitsR N g) (direct_distance h) _ _ _ _ he
  · exact fun _ _ hw => ⟨direct_distance hw,base_min hg hp (to_coord hw)⟩
  · exact fun _ _ _ hw hh => legible.bigger hw hh
  · exact fun _ _ hw => attained hg.smooth.continuous hw
  intro l hl
  obtain ⟨e,c,hw⟩ := optimum N hg hl
  exact ⟨e,c,hw.1,same _ hl _ _ hw d b h⟩

end Climb.Map
