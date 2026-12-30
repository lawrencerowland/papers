import Missing.Corner

/-! A common slope bound along the section. At the moving zero of the
raw profile every member attains the very slope of the limiting corner. -/

noncomputable section
open Filter MeasureTheory Set Topology Real Paired
open scoped ContDiff

namespace Missing

open Paired.Sard Paired.Layout Metric
variable {E : Set ℝ} {x y u v : ℝ}

namespace Cut
variable {E : Set ℝ} {P : Plan E} (W : Cut P) {p : Plane} {x y u v : ℝ}

theorem C_slope (h : u ≤ v) (hv : v ≤ W.τ) :
    W.C u ≤ W.C v ∧ P.k*(W.C v-W.C u) ≤ v-u := by
  have hk := P.kpos
  rcases le_or_gt v 0 with he|he
  · rw [W.C_line (h.trans (he.trans W.tp.le)),W.C_line (he.trans W.tp.le)]
    refine ⟨div_le_div_of_nonneg_right h hk.le,?_⟩
    rw [mul_sub,mul_div_cancel₀ _ hk.ne',mul_div_cancel₀ _ hk.ne']
  obtain ⟨b,hb,rfl⟩ := W.t_onto ⟨he.le,hv⟩
  rw [W.C_at hb]
  rcases le_or_gt u 0 with h'|h'
  · rw [W.C_line (h'.trans W.tp.le)]
    refine ⟨(div_nonpos_of_nonpos_of_nonneg h' hk.le).trans (P.toSource.range _).1,?_⟩
    rw [mul_sub,mul_div_cancel₀ _ hk.ne',t]
    linarith [mul_nonneg hk.le (smoothTransition.nonneg (b-W.p))]
  obtain ⟨a,ha,rfl⟩ := W.t_onto ⟨h'.le,h.trans hv⟩
  have hab : a ≤ b := (W.t_strict.le_iff_le ⟨ha.1,ha.2.trans W.hr.2⟩
    ⟨hb.1,hb.2.trans W.hr.2⟩).mp h
  rw [W.C_at ha]
  refine ⟨P.mono hab,?_⟩
  unfold t
  linarith only [mul_le_mul_of_nonneg_left
    (smoothTransition.monotone (sub_le_sub_right hab W.p)) hk.le]

theorem section_formula (hy : |y| ≤ P.width) :
    W.hill (0,y) = P.metres (W.C (W.τ - P.D₀*|y|)) := by
  have hh := le_min_iff.mp hy
  have ht : ((0:ℝ),y) ∈ central :=
    ⟨by norm_num,by linarith [(abs_le.mp hh.1).1],by linarith [(abs_le.mp hh.1).2]⟩
  have hm : |P.D₀*y| ≤ P.k*min P.q (1/8) := by
    rw [abs_mul,abs_of_pos P.Dpos,mul_comm]
    exact (le_div_iff₀ P.Dpos).mp hh.2
  have ha := hm.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) P.kpos.le).trans_eq
    (by ring : P.k*(1/8) = P.k/8))
  have he := W.R_error ha
  have hl : |P.D₀*y|/P.k ≤ P.q := by
    rw [div_le_iff₀ P.kpos,mul_comm P.q]
    exact hm.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) P.kpos.le)
  rw [W.first_core ht (by norm_num),mul_zero,zero_pow (by decide : 2 ≠ 0),zero_add,
    P.Φ_scale (by linarith [he.1]) (by linarith [W.R_ceiling (P.D₀*y),W.zle,P.δpos])]
  have he' : W.R (-|P.D₀*y|) = W.R (P.D₀*y) := by
    rcases le_total 0 (P.D₀*y) with h|h
    · rw [abs_of_nonneg h,W.R_even]
    rw [abs_of_nonpos h,neg_neg]
  rw [← he',W.R_left (neg_nonpos.mpr (abs_nonneg _)),up,W.N_near
    (by linarith [W.τpos]),abs_mul,abs_of_pos P.Dpos,neg_add_eq_sub]
  congr 1
  ring

theorem section_slope (hx : |x| ≤ P.width) (hy : |y| ≤ P.width) :
    |W.hill (0,x)-W.hill (0,y)| ≤ P.steepness*|x-y| := by
  have ha (u v : ℝ) (huv : |u| ≤ |v|) :
      |P.metres (W.C (W.τ-P.D₀*|u|)) - P.metres (W.C (W.τ-P.D₀*|v|))| ≤
      P.steepness*|u-v| := by
    have hh := W.C_slope (sub_le_sub_left
      (mul_le_mul_of_nonneg_left huv P.Dpos.le) W.τ)
      (sub_le_self _ (mul_nonneg P.Dpos.le (abs_nonneg _)))
    have hr : |v| - |u| ≤ |u-v| := by
      rw [abs_sub_comm u v]
      exact abs_sub_abs_le_abs_sub _ _
    rw [Source.metres,Source.metres,add_sub_add_left_eq_sub,← mul_sub,
      abs_of_nonneg (mul_nonneg (sub_pos.mpr P.gap).le (sub_nonneg.mpr hh.1)),
      Plan.steepness,div_mul_eq_mul_div,le_div_iff₀ P.kpos]
    apply le_trans _ (show (P.M-P.m)*P.D₀*(|v|-|u|) ≤ _ from
      mul_le_mul_of_nonneg_left hr (mul_pos (sub_pos.mpr P.gap) P.Dpos).le)
    linarith only [mul_le_mul_of_nonneg_left hh.2 (sub_pos.mpr P.gap).le]
  rw [W.section_formula hx,W.section_formula hy]
  rcases le_total |x| |y| with h|h
  · exact ha x y h
  rw [abs_sub_comm,abs_sub_comm x y]
  exact ha y x h

def cross := W.τ/P.D₀
def trace (y : ℝ) := W.hill (0,y)
theorem trace_smooth : ContDiff ℝ ∞ W.trace :=
  W.hill_smooth.comp (contDiff_const.prodMk contDiff_id)

theorem cross_pos : 0 < W.cross := div_pos W.τpos P.Dpos
theorem cross_small : W.cross < 1/4 := by
  rw [cross,div_lt_iff₀ P.Dpos]
  linarith [W.τle,P.ksmall,P.wide]

theorem cross_value : W.trace W.cross = P.m := by
  have ht : ((0:ℝ),W.cross) ∈ central :=
    ⟨by norm_num,by linarith [W.cross_pos],W.cross_small⟩
  change W.hill (0,W.cross) = _
  rw [W.first_core ht (by norm_num)]
  simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),zero_add,cross,
    mul_div_cancel₀ _ P.Dpos.ne',← W.R_even W.τ,W.R_left (neg_nonpos.mpr W.τpos.le),
    W.up_high le_rfl,neg_add_cancel,W.C_zero,P.Φ_zero]

theorem cross_speed : deriv W.trace W.cross = -P.steepness := by
  let t := fun y : ℝ => - (P.D₀*y) + W.τ
  have ht : t W.cross = 0 := by
    unfold t cross
    rw [mul_div_cancel₀ _ P.Dpos.ne',neg_add_cancel]
  have hc : Continuous t := by unfold t; fun_prop
  have hne : W.trace =ᶠ[𝓝 W.cross] fun y => P.metres (t y / P.k) := by
    filter_upwards [Ioo_mem_nhds W.cross_pos W.cross_small,
      hc.continuousAt (le_mem_nhds (by rw [ht]; linarith [P.kpos] : -P.k/8 < t W.cross)),
      hc.continuousAt (ge_mem_nhds (by rw [ht]; exact W.tp : t W.cross < W.t W.p)),
      (hc.div_const P.k).continuousAt (Icc_mem_nhds
        (by rw [ht,zero_div]; linarith [P.qpos] : -P.q < t W.cross / P.k)
        (by rw [ht,zero_div]; linarith [P.δpos] : t W.cross / P.k < 1+P.δ))]
      with y hy hn hp hm
    have hcen : ((0:ℝ),y) ∈ central := ⟨by norm_num,by linarith [hy.1],hy.2⟩
    change -P.k/8 ≤ -(P.D₀*y)+W.τ at hn
    have hx : 0 < P.D₀*y := mul_pos P.Dpos hy.1
    have hR : W.R (P.D₀*y) = t y / P.k := by
      rw [← W.R_even,W.R_left (neg_nonpos.mpr hx.le),up,W.N_near (by linarith),
        W.C_line hp]
      unfold t
      ring
    change W.hill (0,y) = _
    rw [W.first_core hcen (by norm_num)]
    simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),zero_add,hR,P.Φ_scale hm.1 hm.2]
  have hd := (((((hasDerivAt_id' W.cross).const_mul P.D₀).neg.add_const W.τ).div_const
    P.k).const_mul (P.M-P.m)).const_add P.m
  rw [hne.deriv_eq,show deriv (fun y => P.metres (t y / P.k)) W.cross = _ from hd.deriv,
    Plan.steepness]
  ring

end Cut

end Missing
