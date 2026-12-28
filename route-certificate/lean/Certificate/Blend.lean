import Certificate.Strip

noncomputable section
open Set Metric Filter Topology Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account Can)
open Water.Wrap Water.Spiral Water.Trade
namespace Route.Gate.Sample

variable {ε δ x y u s t a b c d : ℝ} {N : Ruler} {n : ℕ}


local notation "S" => Real.smoothTransition

def shifted (δ ε x y : ℝ) :=
  sill 0 x + (top 1 x-sill 0 x)*S (y-δ) + ε*sign x

theorem between_rows (h : Small a δ ε) (x : ℝ) (hy : y ∈ Icc δ 1) :
    altered a δ ε x y =
      weight a y * shifted δ ε x y + (1-weight a y)*column 0 x y := by
  rw [altered,north 0 x (show y ∈ Icc (0:ℝ) 1 from ⟨h.pos.le.trans hy.1,hy.2⟩),
    after h.pos hy.1,shifted]
  ring

theorem gap_height (hx : x ∈ strip) : 1 ≤ top 1 x-sill 0 x := by
  linarith [(high hx okP).1,(sill_range (by norm_num : (0:ℝ) ∈ Icc 0 1) x).2]

theorem shifted_lower (h : Small a δ ε) (hx : x ∈ strip) (hy : y ∈ Icc δ (2*a)) :
    shifted δ ε x y ≤ column 0 x y := by
  rw [shifted,north 0 x (show y ∈ Icc (0:ℝ) 1 from
    ⟨h.pos.le.trans hy.1,by linarith [hy.2,h.cap]⟩)]
  have h1 := mul_le_of_le_one_right h.lower.le (sign_range x).2
  have h2 := le_mul_of_one_le_left (h.lower.le.trans (h.gap y hy)) (gap_height hx)
  linarith [h.gap y hy]

theorem shifted_strict (h : Small a δ ε) (hx : x ∈ strip) :
    StrictMonoOn (shifted δ ε x) (Icc δ 1) := by
  intro s hs t ht hst
  have hh (v) (hv : v ∈ Icc δ 1) : v-δ ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr hv.1,by linarith [hv.2,h.pos]⟩
  unfold shifted
  apply add_lt_add_right
  exact add_lt_add_left (mul_lt_mul_of_pos_left
    (step_strict (hh s hs) (hh t ht) (by linarith)) (zero_lt_one.trans_le (gap_height hx))) _

theorem weight_range (a t : ℝ) : weight a t ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (ramp_le ..),sub_le_self _ (ramp_nn ..)⟩

theorem blended (h : Small a δ ε) (hx : x ∈ strip) :
    StrictMonoOn (altered a δ ε x) (Icc δ 1) := by
  intro s hs t ht hst
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨h.pos.le.trans hs.1,hs.2⟩
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨h.pos.le.trans ht.1,ht.2⟩
  have h₁ := shifted_strict h hx hs ht hst
  have h₂ := north_up (by norm_num : (0:ℝ) ∈ Icc 0 1) hx hs' ht' hst
  rcases le_total (2*a) s with hu|hu
  · rw [above h _ hu,above h _ (hu.trans hst.le)]
    exact h₂
  have h₃ := shifted_lower h hx ⟨hs.1,hu⟩
  have h₄ : weight a t ≤ weight a s := sub_le_sub_left
    (ramp_mono (by linarith [h.ap]) hst.le) _
  rw [between_rows h _ hs,between_rows h _ ht]
  have hw := weight_range a t
  apply lt_of_le_of_lt (b:=weight a t*shifted δ ε x s+(1-weight a t)*column 0 x s)
  · linarith [mul_nonneg (sub_nonneg.mpr h₄) (sub_nonneg.mpr h₃)]
  rcases hw.1.eq_or_lt with hv|hv
  · rw [← hv,zero_mul,zero_mul,zero_add,zero_add,sub_zero,one_mul,one_mul]
    exact h₂
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁ hv)
    (mul_le_mul_of_nonneg_left h₂.le (sub_nonneg.mpr hw.2))

theorem gate_increases (h : Small a δ ε) :
    MonotoneOn (altered a δ ε 1.5) (Icc 0 1) := by
  have h₁ := (up_start h (by rw [sign,sill_centre];norm_num : 0 < sign 1.5)).monotoneOn
  have h₂ := (blended h (by norm_num [strip] : (1.5:ℝ) ∈ strip)).monotoneOn
  intro s hs t ht hst
  rcases le_total t δ with h₃|h₃
  · exact h₁ ⟨hs.1,hst.trans h₃⟩ ⟨ht.1,h₃⟩ hst
  rcases le_total δ s with h₄|h₄
  · exact h₂ ⟨h₄,hs.2⟩ ⟨h₃,ht.2⟩ hst
  exact (h₁ ⟨hs.1,h₄⟩ ⟨h.pos.le,le_rfl⟩ h₄).trans (h₂
    ⟨le_rfl,h₃.trans ht.2⟩ ⟨h₃,ht.2⟩ h₃)

theorem thin_range (h : Small a δ ε) (x : ℝ) (hy : y ∈ Icc (0:ℝ) δ) :
    0 < altered a δ ε x y ∧ altered a δ ε x y ≤ 800 := by
  have hu := abs_le.mpr (sign_range x)
  have hv : |ε*sign x*ramp 0 δ y| ≤ 1 := by
    rw [abs_mul,abs_mul,abs_of_pos h.lower,abs_of_nonneg (ramp_nn ..)]
    exact mul_le_one₀ (mul_le_one₀ h.upper (abs_nonneg _) hu) (ramp_nn ..) (ramp_le ..)
  obtain ⟨h₁,h₂⟩ := sill_range (by norm_num : (0:ℝ) ∈ Icc 0 1) x
  rw [thin_row h _ hy]
  constructor <;> linarith [(abs_le.mp hv).1,(abs_le.mp hv).2]

theorem column_range (h : Small a δ ε) (hx : x ∈ strip) (hy : y ∈ Ioo (-2:ℝ) 2) :
    0 < altered a δ ε x y ∧ altered a δ ε x y ≤ 800 := by
  have hold := inside_column (by norm_num : (0:ℝ) ∈ Icc 0 1) hx hy
  rcases le_total y 0 with hl|hl
  · rwa [below h _ hl]
  rcases le_total (2*a) y with hu|hu
  · rwa [above h _ hu]
  rcases le_total y δ with hv|hv
  · exact thin_range h x ⟨hl,hv⟩
  have hi := (blended h hx).monotoneOn
  have he : y ∈ Icc δ 1 := ⟨hv,by linarith [h.cap]⟩
  have hh := hi he ⟨he.1.trans he.2,le_rfl⟩ he.2
  rw [above h x (by linarith [h.cap] : 2*a ≤ 1),(rows 0 x).2.2.2.1] at hh
  exact ⟨(thin_range h x (show δ ∈ Icc (0:ℝ) δ from ⟨h.pos.le,le_rfl⟩)).1.trans_le
    (hi ⟨le_rfl,he.1.trans he.2⟩ he hv),hh.trans (high hx okP).2⟩

end Route.Gate.Sample
