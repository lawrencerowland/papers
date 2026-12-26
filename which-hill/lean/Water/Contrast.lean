import Water.Shape

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient
namespace Water
open MountainPasses

namespace Probe

/-! This file starts at the explicit contrast estimate in the text.
Its deduction from uniform geometric hypotheses is a separate written lemma. -/

/-- A cumulative reading from the inclusive dry area. -/
def below (f : ℂ → ℝ) (x : ℝ) := 1 - dry f x

def Profile (σ F : ℝ → ℝ) (s a K H : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → h ≤ H → ∀ x : ℝ, |x-s| ≤ 5*h →
    |delta F x h - a*delta cusp (x-s) h| ≤ K*h*σ (Real.sqrt h)

/-- Only the three indicated readings are compared here. -/
def Near (F G : ℝ → ℝ) (x h e : ℝ) : Prop :=
  |F (x-h)-G (x-h)| ≤ e ∧ |F x-G x| ≤ e ∧ |F (x+h)-G (x+h)| ≤ e

variable {σ F G A : ℝ → ℝ} {s t a b a₀ K H h L e δ x y r : ℝ}

theorem near_of_fit {f g : ℂ → ℝ} {T : Set ℝ}
    (hf : Fits f A T δ) (hg : Fits g A T δ) (h1 : x-h ∈ T) (h2 : x ∈ T) (h3 : x+h ∈ T) :
    Near (below f) (below g) x h (2*δ) := by
  have he (u : ℝ) (hu : u ∈ T) : |below f u - below g u| ≤ 2*δ := by
    obtain ⟨hfa,hfb⟩ := abs_le.mp (hf _ hu)
    obtain ⟨hga,hgb⟩ := abs_le.mp (hg _ hu)
    unfold below
    rw [abs_le]
    constructor <;> linarith
  exact ⟨he _ h1,he _ h2,he _ h3⟩

theorem Near.flip (he : Near F G x h e) : Near G F x h e :=
  ⟨by rw [abs_sub_comm]; exact he.1,by rw [abs_sub_comm]; exact he.2.1,
    by rw [abs_sub_comm]; exact he.2.2⟩

theorem comparison (hf : Profile σ F s a K H) (hg : Profile σ G t b K H)
    (hh : 0 < h) (hH : h ≤ H)
    (hs : |x-s| ≤ 5*h) (ht : |x-t| ≤ 5*h) (he : Near F G x h e) :
    |a*delta cusp (x-s) h - b*delta cusp (x-t) h| ≤ 4*e + 2*K*h*σ (Real.sqrt h) := by
  have h1 := abs_le.mp (hf h hh hH x hs)
  have h2 := abs_le.mp (hg h hh hH x ht)
  have h3 := abs_le.mp (delta_error he.1 he.2.1 he.2.2)
  rw [abs_le]
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]

/-- The three readings centred on the lower of two proposed pass heights
force an explicit logarithmic discrepancy. -/
theorem cost (hf : Profile σ F s a K H) (hg : Profile σ G t b K H)
    (ha : 0 < a₀) (hb : a₀ ≤ b)
    (hL : L = t-s) (hp : 0 < L) (hl : L < h) (hH : h ≤ H)
    (he : Near F G s h (2*δ)) :
    a₀ * L * Real.log (h/L) ≤ 4*δ + K*h*σ (Real.sqrt h) := by
  have hh := hp.trans hl
  have hc := comparison hf hg hh hH (by rw [sub_self,abs_zero]; linarith)
    (by rw [abs_le]; constructor <;> linarith) he
  rw [sub_self,delta_zero,mul_zero,zero_sub,abs_neg,
    show s-t = -L by linarith] at hc
  have hs := signal hp hl
  have hlog := Real.log_pos ((one_lt_div hp).mpr hl)
  have hn : 0 ≤ delta cusp (-L) h := (by positivity : 0 ≤ 2*L*Real.log (h/L)).trans hs
  have hl' := (mul_le_mul_of_nonneg_left hs ha.le).trans
    (mul_le_mul_of_nonneg_right hb hn)
  linarith [(le_abs_self _).trans hc]

/-- The sharp finite-scale coefficient for the curvature modulus σ.
Substitute h = r² and L = r²σ(r). -/
theorem curvature_price (hf : Profile σ F s a K H) (hg : Profile σ G t b K H)
    (ha : 0 < a₀) (hb : a₀ ≤ b) (hr : 0 < r) (hs : 0 < σ r) (hs' : σ r < 1)
    (hL : t-s = r^2*σ r) (hH : r^2 ≤ H) (he : Near F G s (r^2) (2*δ)) :
    (t-s) * (a₀ * Real.log (1/σ r) - K) ≤ 4*δ := by
  have hp : 0 < t-s := hL.symm ▸ (by positivity : 0 < r^2*σ r)
  have hl : t-s < r^2 := hL.trans_lt (mul_lt_of_lt_one_right (by positivity) hs')
  have hc := cost hf hg ha hb rfl hp hl hH he
  rw [hL,Real.sqrt_sq hr.le,show r^2/(r^2*σ r) = 1/σ r by field_simp] at hc
  rw [hL]
  linarith

def displacement (σ : ℝ → ℝ) (r : ℝ) := r^2*σ r

def scaleAt (σ : ℝ → ℝ) := Function.invFunOn (displacement σ) (Icc 0 1)

def penalty (σ : ℝ → ℝ) (L : ℝ) := Real.log (1 / σ (scaleAt σ L))

theorem step_strict (hw : Modulus σ) :
    StrictMonoOn (displacement σ) (Icc 0 1) := by
  intro u hu v hv huv
  have hv' := hu.1.trans_lt huv
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hw.mono hu hv huv.le)
    (sq_nonneg u))
  exact mul_lt_mul_of_pos_right (by nlinarith [hu.1]) (hw.pos hv' hv.2)

theorem scale_spec (hw : Modulus σ) (hL : L ∈ Icc (0:ℝ) 1) :
    scaleAt σ L ∈ Icc (0:ℝ) 1 ∧ displacement σ (scaleAt σ L) = L := by
  have he : L ∈ displacement σ '' Icc 0 1 :=
    intermediate_value_Icc zero_le_one ((continuousOn_id.pow 2).mul hw.continuous)
      (by simpa [hw.one] using hL)
  exact Function.invFunOn_pos he

theorem scale_positive (hw : Modulus σ) (hl : 0 < L) (hu : L ≤ 1) :
    0 < scaleAt σ L := by
  obtain ⟨hr,he⟩ := scale_spec hw ⟨hl.le,hu⟩
  apply ((step_strict hw).lt_iff_lt (left_mem_Icc.mpr zero_le_one) hr).mp
  rw [he]
  simpa [displacement] using hl

theorem scale_order (hw : Modulus σ) (hl : 0 ≤ L) (hL : L ≤ δ) (hu : δ ≤ 1) :
    scaleAt σ L ≤ scaleAt σ δ := by
  obtain ⟨hr,he⟩ := scale_spec hw ⟨hl,hL.trans hu⟩
  obtain ⟨hr',he'⟩ := scale_spec hw ⟨hl.trans hL,hu⟩
  exact ((step_strict hw).le_iff_le hr hr').mp (by rwa [he,he'])

theorem penalty_order (hw : Modulus σ) (hl : 0 < L) (hL : L ≤ δ) (hu : δ ≤ 1) :
    penalty σ δ ≤ penalty σ L := by
  have hr := (scale_spec hw ⟨hl.le,hL.trans hu⟩).1
  have hr' := (scale_spec hw ⟨hl.le.trans hL,hu⟩).1
  exact Real.log_le_log (one_div_pos.mpr (hw.pos (scale_positive hw
    (hl.trans_le hL) hu) hr'.2)) (one_div_le_one_div_of_le
      (hw.pos (scale_positive hw hl (hL.trans hu)) hr.2)
      (hw.mono hr hr' (scale_order hw hl.le hL hu)))

theorem inverse_price (hf : Profile σ F s a K H) (hg : Profile σ G t b K H)
    (hw : Modulus σ) (ha : 0 < a₀) (hb : a₀ ≤ b) (hh : h ∈ Icc (0:ℝ) 1)
    (hh' : σ h < 1) (hH : h^2 ≤ H) (hst : s < t)
    (hL : t-s ≤ h^2*σ h) (he : ∀ x, |F x-G x| ≤ 2*δ) :
    (t-s) * (a₀ * penalty σ (t-s) - K) ≤ 4*δ := by
  have hl := sub_pos.mpr hst
  have hu : t-s ≤ 1 := by
    have hm := (step_strict hw).monotoneOn hh (right_mem_Icc.mpr zero_le_one) hh.2
    rw [displacement,displacement,hw.one,one_pow,one_mul] at hm
    exact hL.trans hm
  obtain ⟨hr,hr'⟩ := scale_spec hw ⟨hl.le,hu⟩
  have hle := ((step_strict hw).le_iff_le hr hh).mp (hr'.trans_le hL)
  have hp := scale_positive hw hl hu
  exact curvature_price hf hg ha hb hp (hw.pos hp hr.2)
    ((hw.mono hr hh hle).trans_lt hh') hr'.symm
    (le_trans (by nlinarith) hH) ⟨he _,he _,he _⟩

/-- Once coarsely localized, no connected family is required. -/
theorem fine_resolution (hf : Profile σ F s a K H) (hg : Profile σ G t b K H)
    (hw : Modulus σ) (ha : 0 < a₀) (hb : a₀ ≤ b) (hh : h ∈ Icc (0:ℝ) 1)
    (hh' : σ h < 1) (hH : h^2 ≤ H) (hst : s < t) (hL : t-s ≤ h^2*σ h)
    (hcoarse : 4 ≤ a₀ * penalty σ (t-s) - K)
    (hd : δ ≤ 1) (he : ∀ x, |F x-G x| ≤ 2*δ) :
    (t-s) * (a₀ * penalty σ δ - K) ≤ 4*δ := by
  have hp := inverse_price hf hg hw ha hb hh hh' hH hst hL he
  have htd : t-s ≤ δ := by
    linarith [mul_le_mul_of_nonneg_left hcoarse (sub_pos.mpr hst).le]
  exact le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_left
      (penalty_order hw (sub_pos.mpr hst) htd hd) ha.le) le_rfl) (sub_pos.mpr hst).le) hp

theorem penalty_power (hw : Modulus σ) {α : ℝ} (hα : 0 < α)
    (hpow : ∀ r ∈ Icc (0:ℝ) 1, σ r = r ^ α) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    penalty σ δ = α/(2+α)*Real.log (1/δ) := by
  obtain ⟨hr,he⟩ := scale_spec hw ⟨hδ.le,hδ'⟩
  have hp := scale_positive hw hδ hδ'
  have hn := congrArg Real.log he
  rw [displacement,hpow _ hr,Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_rpow hp] at hn
  rw [penalty,hpow _ hr,one_div,Real.log_inv,Real.log_rpow hp,one_div,Real.log_inv,← hn]
  norm_num
  field_simp
  ring

theorem penalty_diverges (hw : Modulus σ) :
    Tendsto (penalty σ) (𝓝[>] 0) atTop := by
  apply Filter.tendsto_atTop.mpr
  intro c
  have he := Metric.continuousWithinAt_iff.mp
    (hw.continuous 0 (left_mem_Icc.mpr zero_le_one)) _ (Real.exp_pos (-c))
  obtain ⟨u,hu,hsub⟩ := he
  let p := min 1 (u/2)
  have hp : 0 < p := lt_min one_pos (by positivity)
  have hp' : p ≤ 1 := min_le_left _ _
  have hm := hsub (show p ∈ Icc (0:ℝ) 1 from ⟨hp.le,hp'⟩)
    (by rw [Real.dist_eq,sub_zero,abs_of_pos hp]; have := min_le_right (1:ℝ) (u/2); unfold p; linarith)
  have hps := hw.pos hp hp'
  rw [hw.zero,Real.dist_eq,sub_zero,abs_of_pos hps] at hm
  have hl := Real.log_lt_log hps hm
  rw [Real.log_exp] at hl
  have hb : 0 < displacement σ p := mul_pos (by positivity) hps
  filter_upwards [Ioo_mem_nhdsGT hb,Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with δ hd hd'
  obtain ⟨hr,hr'⟩ := scale_spec hw (Ioo_subset_Icc_self hd')
  have hle := ((step_strict hw).lt_iff_lt hr (show p ∈ Icc (0:ℝ) 1 from ⟨hp.le,hp'⟩)).mp
    (hr'.trans_lt hd.2)
  have hll := Real.log_le_log (hw.pos (scale_positive hw hd.1 hd'.2.le) hr.2)
    (hw.mono hr ⟨hp.le,hp'⟩ hle.le)
  rw [penalty,one_div,Real.log_inv]
  linarith

end Probe
end Water
