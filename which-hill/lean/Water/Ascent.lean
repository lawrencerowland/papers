import Water.Easing

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Fare
open Paired Paired.Sard

open Last RootRidge FixedFloor
open scoped NNReal

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


open Echo (q q_pos base correction crest_smooth)

variable {H : ℝ} {B : ℝ → ℝ}

def height (B : ℝ → ℝ) (v : ℝ) :=
  400 + (q (rowV v) * portion B v * Echo.crest (rowV v) - q (rowV v)^2 * base (rowV v))
def side (u : ℝ) (B : ℝ → ℝ) (v : ℝ) := (gain u - B v)*sin (v^3)/16
def traverse (u : ℝ) (B : ℝ → ℝ) (v : ℝ) : Plane := (side u B v,rowV v)
def benign (y : ℝ) :=
  0 < Echo.crest y ∧ 0 < deriv Echo.crest y ∧ correction y ≤ q y * Echo.crest y
def ready (H : ℝ) :=
  4 ≤ H ∧ broad H ∧ ∀ v ≥ H, benign (rowV v)

theorem large : ∀ᶠ H in atTop, ready H := by
  obtain ⟨C,hC,hc⟩ := transition_factor
  have hl : Tendsto rowV atTop (𝓝[>] 0) := by
    have ht := (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 6
    rw [zero_pow (by norm_num : 6 ≠ 0)] at ht
    exact tendsto_nhdsWithin_iff.mpr ⟨ht,by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      exact show 0 < t⁻¹^6 by positivity⟩
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hl.eventually near_cost)
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop (4:ℝ),
    eventually_ge_atTop (12*C)] with H h₀ h₁ h₂
  refine ⟨h₁,fun s hs => (hc s hs).trans (mul_le_mul_of_nonneg_right ?_
    (smoothTransition.nonneg _)),fun _ h => hM _ (h₀.trans h)⟩
  have hh : 1 ≤ H^2 := by nlinarith
  nlinarith

theorem rowV_pos (hv : 0 < v) : 0 < rowV v := by unfold rowV;positivity
theorem rowV_small (hv : 4 ≤ v) : rowV v ∈ shallow := by
  have hp : 0 < v := by linarith
  refine ⟨rowV_pos hp,?_⟩
  exact (pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num : (0:ℝ)<4) hv) 6).trans
    (by norm_num)

theorem phase_eq (hv : 0 < v) : RootRidge.phase (rowV v) = v^3 := by
  rw [RootRidge.phase,rowV,show v⁻¹^6 = (v⁻¹^3)^2 by ring,sqrt_sq (by positivity)]
  field_simp

theorem side_bdd (u : ℝ) (hb : B v ∈ Icc (0:ℝ) 1) : |side u B v| ≤ 1/16 := by
  rw [side,abs_div,abs_of_pos (by norm_num : (0:ℝ)<16),abs_mul]
  refine div_le_div_of_nonneg_right (mul_le_one₀ ?_ (abs_nonneg _) (abs_sin_le_one _))
    (by norm_num)
  rw [abs_le]
  constructor <;> linarith [hb.1,hb.2,(gain_bound u).1,(gain_bound u).2]

theorem height_eq (hu : 98 ≤ u) (hv : 4 ≤ v) (hb : B v ∈ Icc (0:ℝ) 1) :
    bank u (traverse u B v) = height B v := by
  obtain ⟨hp,hq⟩ := rowV_small hv
  have hx : |side u B v| ≤ 8/5 := by linarith [side_bdd u hb]
  have hd : portion B v = bump (side u B v-centre u (rowV v)) := by
    rw [swing_near u hq,bonus_off hu,zero_mul,add_zero,mul_one,phase_eq (by linarith)]
    unfold portion opening bump side
    congr 1
    ring
  have ht (z : ℝ) : S z = expNegInvGlue z * Echo.den z := by
    rw [smoothTransition,div_eq_mul_inv,Echo.den]
  rw [traverse,bank,right_side _ _ hp.le,taper_full hx,one_mul,ground_right hp.le,
    RootRidge.row,extra,smoothTransition.zero_of_nonpos (by linarith : rowV v-1 ≤ 0),
    ht,ht,ht,(Echo.q_powers hp).1,(Echo.q_powers hp).2,height,hd]
  unfold Echo.crest base q
  ring


theorem v_speed (hv : 0 < v) : HasDerivAt rowV (-6/v^7) v := by
  convert ((hasDerivAt_id' v).inv hv.ne').fun_pow 6 using 1
  norm_num
  field_simp

theorem v_decay (hv : 0 < v) :
    HasDerivAt (q ∘ rowV) (q (rowV v)*(-3*v^5/2)) v := by
  convert (q_rate (rowV_pos hv)).comp v (v_speed hv) using 1
  unfold rowV
  field_simp
  ring

theorem downwards (h : ready H) (m : Margin H v B) :
    DifferentiableAt ℝ (height B) v ∧ deriv (height B) v ≤ 0 := by
  have hy := rowV_pos m.vp
  obtain ⟨hz,hz',hj⟩ := h.2.2 v m.late
  have ht := (crest_smooth.differentiable (by simp) (rowV v)).hasDerivAt.comp v (v_speed m.vp)
  have hf := ((((v_decay m.vp).fun_mul m.smooth_part.hasDerivAt).fun_mul ht).fun_sub
    ((Echo.cost_derivative (rowV v)).comp v (v_speed m.vp))).const_add 400
  refine ⟨hf.differentiableAt,?_⟩
  have hp := m.vp
  have hq := q_pos hy
  have hw := hq.trans_le m.extra
  have h₁ := mul_le_mul_of_nonneg_left (m.growth h.2.1) hq.le
  have h₂ := mul_le_mul_of_nonneg_right h₁ hz.le
  have h₃ := hj.trans (mul_le_mul_of_nonneg_right m.extra hz.le)
  have hr : 6/v^7 ≤ v^5 := by
    rw [div_le_iff₀ (by positivity),← pow_add]
    exact le_trans (by norm_num : (6:ℝ) ≤ 2^(5+7)) (pow_le_pow_left₀ (by norm_num) m.enough _)
  have ha := mul_le_mul h₃ hr (by positivity) (mul_nonneg hw.le hz.le)
  have hb := mul_le_mul_of_nonneg_left ha hq.le
  have hc : 0 ≤ q (rowV v) * portion B v * deriv Echo.crest (rowV v) * (6/v^7) := by positivity
  change 0 < deriv Echo.crest (rowV v) at hz'
  change deriv (fun z => 400 + (((q ∘ rowV) z * portion B z) * (Echo.crest ∘ rowV) z -
    ((fun t => q t ^ 2 * base t) ∘ rowV) z)) v ≤ 0
  rw [hf.deriv]
  simp only [Function.comp_apply,neg_div,neg_mul,mul_neg]
  linarith only [h₂,hb,hc]


theorem fair (h : ready H) (hu : 98 ≤ u)
    (m : ∀ z ≥ a, Margin H z B) :
    AntitoneOn (bank u ∘ traverse u B) (Ici a) := by
  have hh : DifferentiableOn ℝ (height B) (Ici a) := fun _ hx =>
    (downwards h (m _ hx)).1.differentiableWithinAt
  have ht := antitoneOn_of_deriv_nonpos (convex_Ici _) hh.continuousOn
    (hh.mono interior_subset) (fun _ hx => (downwards h (m _ (interior_subset hx))).2)
  have he (z : ℝ) (hz : z ∈ Ici a) : (bank u ∘ traverse u B) z = height B z :=
    height_eq hu (h.1.trans (m _ hz).late) ⟨(m _ hz).start,(m _ hz).cap⟩
  intro s hs t ht' hst
  rw [he s hs,he t ht']
  exact ht hs ht' hst

theorem fair_dry (h : ready H) (hu : 98 ≤ u) (m : Margin H v B) :
    400 ≤ bank u (traverse u B v) := by
  have hv := h.1.trans m.late
  have hp := m.vp
  obtain ⟨hl,hr⟩ := rowV_small hv
  refine step_band (x := side u B v) ⟨hl,by linarith⟩ ?_
  rw [swing_near u hr,bonus_off hu,zero_mul,add_zero,mul_one,phase_eq hp,side]
  rw [show (gain u-B v)*sin (v^3)/16-gain u*sin (v^3)/16 =
    -(B v*sin (v^3))/16 by ring,abs_div,abs_neg,abs_mul,
    abs_of_nonneg m.start,abs_of_pos (by norm_num : (0:ℝ)<16)]
  have he : 64*rowV v ≤ (H/v)^2 := by
    unfold rowV
    field_simp
    have ht := pow_le_pow_left₀ (by norm_num) h.1 2
    have hk := pow_le_pow_left₀ (by norm_num) hv 4
    linarith [mul_le_mul ht hk (by norm_num) (sq_nonneg H)]
  linarith [m.gap,mul_le_of_le_one_right m.start (abs_sin_le_one (v^3))]

end Water.Fare
