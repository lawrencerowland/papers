import Climb.Offers
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
open Water Water.Detour Detours
open Detours.Descent (fits Can fits_iff Account)
namespace Climb.Map


variable {x y u v d a b s t c r M η : ℝ} {f g : Plane → ℝ} {k : ℕ} {i j : Bool}
variable {N : Ruler} {p q z : Plane}

variable {l w ε : ℝ} {φ : ℝ → ℝ}

theorem wait_until (h : fitsR N f d c) (hd : d ≤ r) (hc : c ≤ b) : fitsR N f r b := by
  have hh : legible N f Q Q (r-d) 0 := by
    refine ⟨⟨fun _ => Q,sub_nonneg.mpr hd,rfl,rfl,?_,?_⟩,fun _ => 0,by simp,?_⟩
    · exact fun _ => on_frame (by norm_num [strip]) (by norm_num [strip])
    · intro s t hst
      rw [Ruler.step,sub_self,N.axis,abs_zero]
      exact sub_nonneg.mpr hst
    intro s t _ _ _
    exact ⟨le_rfl,by simp⟩
  have hu := legible.join (legible.bigger h hc) hh
  rwa [add_sub_cancel,add_zero] at hu

theorem close_budget (hf : Continuous f) (h : ∀ z > b, fitsR N f d z) :
    fitsR N f d b := by
  have hc : IsClosed {z | fitsR N f d z} :=
    (closed N hf).preimage (continuous_const.prodMk continuous_id)
  have hh : Ioi b ⊆ {z | fitsR N f d z} := fun z hz => h z hz
  have he := closure_minimal hh hc
  rw [closure_Ioi] at he
  exact he (left_mem_Ici)

theorem charge_bound (h : fitsR N f d c) (hl : 0 < l)
    (hc : d + excess b l c ≤ r) (hs : r-2*N.diag ≤ l*ε) : c ≤ b+ε := by
  apply le_of_mul_le_mul_left _ hl
  rw [mul_add]
  linarith [direct_distance h,fee_floor b c hl.le]

/-- Exact cap feasibility is encoded by a family of score threshold questions.
This includes unattainable caps. -/
theorem recover (hf : Continuous f) :
    fitsR N f d b ↔ ∀ l : ℝ, 0 < l → ∃ e c, fitsR N f e c ∧ e + excess b l c ≤ d := by
  constructor
  · exact fun h l _ => ⟨d,b,h,by rw [fee_zero l le_rfl,add_zero]⟩
  intro H
  apply close_budget hf
  intro z hz
  let rate := (|d|+1)/(z-b)
  have hr : 0 < rate := div_pos (by positivity) (sub_pos.mpr hz)
  obtain ⟨e,c,h,hu⟩ := H rate hr
  have hh : d-2*N.diag ≤ rate*(z-b) := by
    unfold rate
    rw [div_mul_cancel₀ _ (sub_pos.mpr hz).ne']
    linarith [N.diag_range.1,le_abs_self d]
  exact wait_until h (by linarith [fee_nonneg b c hr.le]) (by
    linarith [charge_bound h hr hu hh])

theorem exact_test (N : Ruler) (hf : Admissible f) (d b : ℝ) :
    fitsR N f d b ↔ ∀ l : ℝ, 0 < l →
      ∀ e c, optimal N f (excess b l) e c → e+excess b l c ≤ d := by
  rw [recover hf.smooth.continuous]
  constructor
  · intro h l hl e c hopt
    obtain ⟨x,y,hxy,hv⟩ := h l hl
    exact (hopt.2 x y hxy).trans hv
  intro h l hl
  obtain ⟨e,c,hw⟩ := priced N hf b hl.le
  exact ⟨e,c,hw.1,h l hl e c hw⟩

def scores (N : Ruler) (f : Plane → ℝ) (b : ℝ) : Set ℝ :=
  {r | ∃ l : ℝ, 0 < l ∧ ∃ e c, optimal N f (excess b l) e c ∧ r = e+excess b l c}

theorem upper_test (hf : Admissible f) :
    d ∈ upperBounds (scores N f b) ↔ fitsR N f d b := by
  rw [exact_test N hf]
  constructor
  · exact fun h l hl e c hw => h ⟨l,hl,e,c,hw,rfl⟩
  rintro h _ ⟨l,hl,e,c,hw,rfl⟩
  exact h _ hl _ _ hw

theorem reads_distance (hf : Admissible f) :
    IsLUB (scores N f b) d ↔ shortestR N f b d := by
  constructor
  · exact fun h => ⟨(upper_test hf).mp h.1,fun e he => h.2 ((upper_test hf).mpr he)⟩
  exact fun h => ⟨(upper_test hf).mpr h.1,fun _ he => h.2 _ ((upper_test hf).mp he)⟩

theorem reads_feasibility (hf : Admissible f) :
    BddAbove (scores N f b) ↔ ∃ d, fitsR N f d b :=
  exists_congr fun _ => upper_test hf

end Climb.Map
