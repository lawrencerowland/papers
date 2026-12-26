import Water.Contrast

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient
namespace Water
open MountainPasses

namespace Probe

/-! Two exterior triples separate two possible pass positions even
when the coefficients of their logarithmic singularities are unknown. -/

variable {σ F G : ℝ → ℝ} {a b a₀ K H h s t x y u v e δ z : ℝ}

theorem drop (ha : a₀ ≤ a) (hb : a ≤ b) (hp : 0 < a₀)
    (hu : u ∈ Icc (2:ℝ) 4) (hv : v ∈ Icc (2:ℝ) 4) (huv : u ≤ v) :
    a₀ * (v-u) / 16 ≤ b*psi u - a*psi v := by
  have hd := psi_drop hu hv huv
  have h1 := mul_le_mul_of_nonneg_left hd hp.le
  have h2 := mul_le_mul_of_nonneg_right ha
    (show 0 ≤ psi u - psi v by linarith)
  have h3 := mul_le_mul_of_nonneg_right hb (psi_pos hu).le
  linarith

theorem compare_left (hf : Profile σ F s a K H) (hg : Profile σ G t b K H)
    (hp : 0 < a₀) (hb : a₀ ≤ b) (hab : b ≤ a)
    (hh : 0 < h) (hH : h ≤ H) (hst : s ≤ t)
    (hl : 2*h ≤ s-x) (hr : t-x ≤ 4*h) (he : Near F G x h e) :
    a₀*(t-s) ≤ 64*e + 32*K*h*σ (Real.sqrt h) := by
  let u := (s-x)/h
  let v := (t-x)/h
  have hu : u ∈ Icc (2:ℝ) 4 :=
    ⟨(le_div_iff₀ hh).mpr hl,(div_le_iff₀ hh).mpr (by linarith)⟩
  have hv : v ∈ Icc (2:ℝ) 4 :=
    ⟨(le_div_iff₀ hh).mpr (by linarith),(div_le_iff₀ hh).mpr hr⟩
  have huv : u ≤ v := div_le_div_of_nonneg_right (by linarith) hh.le
  have hc := comparison hf hg hh hH (by rw [abs_le]; constructor <;> linarith)
    (by rw [abs_le]; constructor <;> linarith) he
  have hs : u*h = s-x := div_mul_cancel₀ _ hh.ne'
  have ht : v*h = t-x := div_mul_cancel₀ _ hh.ne'
  rw [show x-s = -(u*h) by linarith,show x-t = -(v*h) by linarith,
    left_shape _ hh,left_shape _ hh] at hc
  have hd := mul_le_mul_of_nonneg_left (drop hb hab hp hu hv huv) hh.le
  have hz : h*(v-u) = t-s := by linarith
  linarith [(le_abs_self _).trans hc,congrArg (fun w => a₀*w) hz]

theorem compare_right (hf : Profile σ F s a K H) (hg : Profile σ G t b K H)
    (hp : 0 < a₀) (ha : a₀ ≤ a) (hab : a ≤ b)
    (hh : 0 < h) (hH : h ≤ H) (hst : s ≤ t)
    (hl : 2*h ≤ x-t) (hr : x-s ≤ 4*h) (he : Near F G x h e) :
    a₀*(t-s) ≤ 64*e + 32*K*h*σ (Real.sqrt h) := by
  let u := (x-t)/h
  let v := (x-s)/h
  have hu : u ∈ Icc (2:ℝ) 4 :=
    ⟨(le_div_iff₀ hh).mpr hl,(div_le_iff₀ hh).mpr (by linarith)⟩
  have hv : v ∈ Icc (2:ℝ) 4 :=
    ⟨(le_div_iff₀ hh).mpr (by linarith),(div_le_iff₀ hh).mpr hr⟩
  have huv : u ≤ v := div_le_div_of_nonneg_right (by linarith) hh.le
  have hc := comparison hf hg hh hH (by rw [abs_le]; constructor <;> linarith)
    (by rw [abs_le]; constructor <;> linarith) he
  have ht : u*h = x-t := div_mul_cancel₀ _ hh.ne'
  have hs : v*h = x-s := div_mul_cancel₀ _ hh.ne'
  rw [← ht,← hs,right_shape _ hh,right_shape _ hh] at hc
  have hd := mul_le_mul_of_nonneg_left (drop ha hab hp hu hv huv) hh.le
  have hz : h*(v-u) = t-s := by linarith
  linarith [(le_abs_self _).trans hc,congrArg (fun w => a₀*w) hz]

theorem two_triples (hf : Profile σ F s a K H) (hg : Profile σ G t b K H)
    (hp : 0 < a₀) (ha : a₀ ≤ a) (hb : a₀ ≤ b)
    (hh : 0 < h) (hH : h ≤ H) (hst : s ≤ t)
    (hl : 2*h ≤ s-x) (hl' : t-x ≤ 4*h)
    (hr : 2*h ≤ y-t) (hr' : y-s ≤ 4*h)
    (he : Near F G x h e) (he' : Near F G y h e) :
    a₀*(t-s) ≤ 64*e + 32*K*h*σ (Real.sqrt h) := by
  rcases le_total a b with hab|hba
  · exact compare_right hf hg hp ha hab hh hH hst hr hr' he'
  exact compare_left hf hg hp hb hba hh hH hst hl hl' he

def triple (x h : ℝ) : Set ℝ := {x-h,x,x+h}
def six (z h : ℝ) := triple (z-2*h) h ∪ triple (z+3*h) h

theorem near_of_levels {T : Set ℝ} (hT : triple x h ⊆ T)
    (hread : ∀ t ∈ T, |F t - G t| ≤ e) : Near F G x h e :=
  ⟨hread _ (hT (by simp [triple])),hread _ (hT (by simp [triple])),
    hread _ (hT (by simp [triple]))⟩

/-- The unknown two coefficients need only have a common positive lower bound. -/
theorem six_readings (hf : Profile σ F s a K H) (hg : Profile σ G t b K H)
    (hp : 0 < a₀) (ha : a₀ ≤ a) (hb : a₀ ≤ b)
    (hh : 0 < h) (hH : h ≤ H) (hs : s ∈ Icc z (z+h)) (ht : t ∈ Icc z (z+h))
    (hread : ∀ u ∈ six z h, |F u-G u| ≤ e) :
    a₀* |s-t| ≤ 64*e + 32*K*h*σ (Real.sqrt h) := by
  have hleft : Near F G (z-2*h) h e := near_of_levels subset_union_left hread
  have hright : Near F G (z+3*h) h e := near_of_levels subset_union_right hread
  rcases le_total s t with hst|hts
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hst)]
    exact two_triples hf hg hp ha hb hh hH hst
      (by linarith [hs.1]) (by linarith [ht.2]) (by linarith [ht.2]) (by linarith [hs.1])
      hleft hright
  rw [abs_of_nonneg (sub_nonneg.mpr hts)]
  exact two_triples hg hf hp hb ha hh hH hts
    (by linarith [ht.1]) (by linarith [hs.2]) (by linarith [hs.2]) (by linarith [ht.1])
    hleft.flip hright.flip

/-- A literal area survey of two terrains, with view-independent errors.
The profile estimate is an explicit premise for each terrain. -/
theorem six_waterlines {f g : ℂ → ℝ} {A : ℝ → ℝ} {P Q : ℂ}
    (hf : Profile σ (below f) (passHeight f P Q) a K H)
    (hg : Profile σ (below g) (passHeight g P Q) b K H)
    (hp : 0 < a₀) (ha : a₀ ≤ a) (hb : a₀ ≤ b)
    (hh : 0 < h) (hH : h ≤ H) (hs : passHeight f P Q ∈ Icc z (z+h))
    (ht : passHeight g P Q ∈ Icc z (z+h))
    (hF : Fits f A (six z h) δ) (hG : Fits g A (six z h) δ) :
    |passHeight f P Q - passHeight g P Q| ≤ (128*δ + 32*K*h*σ (Real.sqrt h))/a₀ := by
  rw [le_div_iff₀ hp,mul_comm,show 128*δ = 64*(2*δ) by ring]
  apply six_readings hf hg hp ha hb hh hH hs ht
  intro x hx
  obtain ⟨hfa,hfb⟩ := abs_le.mp (hF x hx)
  obtain ⟨hga,hgb⟩ := abs_le.mp (hG x hx)
  unfold below
  rw [abs_le]
  constructor <;> linarith

end Probe
end Water
