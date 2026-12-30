import Missing.Profiles

/-! Critical heights of the two one-dimensional profiles. In particular,
a regular passage through zero must not contribute a stationary value. -/

noncomputable section
open Filter MeasureTheory Set Topology Real Paired
open scoped ContDiff

namespace Missing

theorem shift_critical {F G : ℝ → ℝ} {u c : ℝ} (hf : ContDiff ℝ ∞ F)
    (h : ∀ᶠ y in 𝓝 u, G y = F (y+c)) (hd : deriv G u = 0) :
    deriv F (u+c) = 0 := by
  have he : G =ᶠ[𝓝 u] (F ∘ fun x => x+c) := h
  rw [he.deriv_eq,
    ((hf.differentiable (by simp) _).hasDerivAt.comp u ((hasDerivAt_id' u).add_const c)).deriv,
    mul_one] at hd
  exact hd

theorem reflect_critical {F G : ℝ → ℝ} {u c : ℝ} (hf : ContDiff ℝ ∞ F)
    (h : ∀ᶠ y in 𝓝 u, G y = F (c-y)) (hd : deriv G u = 0) :
    deriv F (c-u) = 0 := by
  have he : G =ᶠ[𝓝 u] (F ∘ fun x => c-x) := h
  rw [he.deriv_eq,
    ((hf.differentiable (by simp) _).hasDerivAt.comp u ((hasDerivAt_id' u).const_sub c)).deriv,
    mul_neg_one] at hd
  exact neg_eq_zero.mp hd

namespace Cut
variable {E : Set ℝ} {P : Plan E} (W : Cut P) {u v w : ℝ}

theorem C_pos (hw : w ∈ Ioc 0 W.τ) : 0 < W.C w := by
  obtain ⟨u,hu,rfl⟩ := W.t_onto ⟨hw.1.le,hw.2⟩
  rw [W.C_at hu]
  have h1 : 0 < u := lt_of_not_ge fun h => hw.1.not_ge ((W.t_mono h).trans_eq W.t_zero)
  exact P.toSource.pos h1 (hu.2.trans W.hr.2)

theorem R_left_critical (hw : w ≤ 0) (hd : deriv W.R w = 0) :
    P.metres (W.R w) ∈ E ∧ 0 < W.R w := by
  rcases hw.eq_or_lt with he|he
  · rw [he,W.R_zero]
    exact ⟨W.retained,W.zpos⟩
  rcases lt_trichotomy w (-W.τ) with h|h|h
  · have hl : W.R =ᶠ[𝓝 w] W.N := by
      filter_upwards [ge_mem_nhds h, ge_mem_nhds he] with y hy hy'
      rw [W.R_left hy',W.up_low hy]
    exact (W.N_moves _ (hl.deriv_eq.symm.trans hd)).elim
  · have hl : W.R =ᶠ[𝓝 w] fun x => (x+W.τ)/P.k := by
      filter_upwards [ge_mem_nhds he,
        le_mem_nhds (show -W.τ-P.k/8 < w by linarith [P.kpos]),
        ge_mem_nhds (show w < W.t W.p-W.τ by linarith [W.tp])] with y hy hl hr
      rw [W.R_left hy,up,W.N_near hl,W.C_line (by linarith)]
      ring
    rw [hl.deriv_eq,(((hasDerivAt_id' w).add_const W.τ).div_const P.k).deriv] at hd
    exact (div_ne_zero one_ne_zero P.kpos.ne' hd).elim
  have heq : W.R w = W.C (w+W.τ) := (W.R_left hw).trans (W.up_high h.le)
  have hm : w+W.τ ∈ Ioo 0 W.τ := ⟨by linarith,by linarith⟩
  rw [heq]
  refine ⟨by_contra (fun hn => W.C_moves hm hn (shift_critical W.C_smooth ?_ hd)),
    W.C_pos ⟨hm.1,hm.2.le⟩⟩
  filter_upwards [Icc_mem_nhds h he] with x hx
  rw [W.R_left hx.2,W.up_high hx.1]

theorem R_critical (hd : deriv W.R w = 0) : P.metres (W.R w) ∈ E ∧ 0 < W.R w := by
  rcases le_total w 0 with h|h
  · exact W.R_left_critical h hd
  have h' : deriv W.R (0-w) = 0 := reflect_critical W.R_smooth
    (Eventually.of_forall (fun y => by rw [zero_sub,W.R_even])) hd
  rw [zero_sub] at h'
  rw [← W.R_even]
  exact W.R_left_critical (neg_nonpos.mpr h) h'

theorem T_bounds (hw : w ∈ Icc (-1) 2) : W.T w ∈ Icc (-1:ℝ) 2 := by
  have hh := W.joint_eq
  have ha := W.finish_eq
  rcases le_total w (2*W.τ) with h|h
  · rw [W.T_low h]
    exact ⟨W.le_J.mpr (W.b_lo.trans_le hw.1),(W.J_le.mpr
      (h.trans_eq W.b_hi.symm)).trans (by norm_num)⟩
  rcases le_total w W.joint with h'|h'
  · rw [W.T_first ⟨h,h'⟩]
    have he := rise_range (show w-2*W.τ ∈ Icc 0 (1/2) by
      unfold joint at h'; constructor <;> linarith)
    exact ⟨by linarith [he.1],by linarith [he.2]⟩
  rcases le_total w W.centre with h''|h''
  · rw [W.T_down ⟨h',h''⟩]
    have he := W.D_range (show W.centre-w ∈ Icc 0 W.d from ⟨by linarith,by linarith⟩)
    exact ⟨by linarith [he.1],by linarith [he.2]⟩
  rcases le_total w (3/2) with h₃|h₃
  · rw [W.T_up ⟨h'',h₃⟩]
    have he := W.D_range (show w-W.centre ∈ Icc 0 W.d from ⟨by linarith,by linarith⟩)
    exact ⟨by linarith [he.1],by linarith [he.2]⟩
  rw [W.T_last h₃]
  have he := rise_range (show 2-w ∈ Icc 0 (1/2) from ⟨by linarith [hw.2],by linarith⟩)
  exact ⟨by linarith [he.2],by linarith [he.1]⟩

theorem T_centre : W.T W.centre = 0 := by
  rw [W.T_up ⟨le_rfl,W.order.2.2.2.1.le⟩,sub_self,W.D_start le_rfl]

theorem hollow (hw : w ∈ Icc W.joint (3/2)) : 0 ≤ W.T w := by
  rcases le_total w W.centre with h|h
  · rw [W.T_down ⟨hw.1,h⟩]
    exact (W.D_range ⟨by linarith,by linarith [W.joint_eq,hw.1]⟩).1
  rw [W.T_up ⟨h,hw.2⟩]
  exact (W.D_range ⟨by linarith,by linarith [W.finish_eq,hw.2]⟩).1

theorem T_critical (hd : deriv W.T w = 0) :
    P.metres (W.T w) ∈ E ∧ (W.T w = 0 → w = W.centre) := by
  have ho := W.order
  have h1 := W.joint_eq
  have h2 := W.finish_eq
  have hj : W.joint = 2*W.τ+1/2 := rfl
  have hM : P.metres 1 ∈ E := by
    rw [Source.metres,mul_one,add_sub_cancel]
    exact P.last.1
  rcases lt_trichotomy w (2*W.τ) with h|h|h
  · have he : W.T =ᶠ[𝓝 w] W.J := by
      filter_upwards [ge_mem_nhds h] with y hy using W.T_low hy
    exact (W.J_moves _ (he.deriv_eq.symm.trans hd)).elim
  · have he : W.T =ᶠ[𝓝 w] fun y => y - 2*W.τ := by
      filter_upwards [Icc_mem_nhds (by linarith : 2*W.τ-1/3 < w)
        (by linarith : w < 2*W.τ+1/4)] with y hy
      rcases le_total y (2*W.τ) with hy'|hy'
      · rw [W.T_low hy',W.J_near hy.1]
      rw [W.T_first ⟨hy',by linarith [hy.2]⟩,rise_start (by linarith [hy.2])]
    rw [he.deriv_eq,((hasDerivAt_id' w).sub_const _).deriv] at hd
    exact (one_ne_zero hd).elim
  rcases lt_trichotomy w W.joint with h'|h'|h'
  · have hz : deriv rise (w+ -(2*W.τ)) = 0 := by
      refine shift_critical rise_smooth ?_ hd
      filter_upwards [Icc_mem_nhds h h'] with y hy
      rw [W.T_first hy,sub_eq_add_neg]
    exact ((rise_speed (w := w+ -(2*W.τ)) (by linarith)).ne' hz).elim
  · rw [h',W.T_first ⟨ho.2.1.le,le_rfl⟩,rise_end (by linarith)]
    exact ⟨hM,fun e => (one_ne_zero e).elim⟩
  rcases lt_trichotomy w W.centre with h''|h''|h''
  · have hz : deriv W.D (W.centre-w) = 0 := by
      refine reflect_critical W.D_smooth ?_ hd
      filter_upwards [Icc_mem_nhds h' h''] with y hy using W.T_down hy
    rw [W.T_down ⟨h'.le,h''.le⟩]
    have hh : W.centre-w ∈ Ioc 0 W.d := ⟨by linarith,by linarith⟩
    exact ⟨by_contra (fun hn => W.D_moves ⟨hh.1.le,hh.2⟩ hn hz),
      fun e => ((W.D_pos hh).ne' e).elim⟩
  · rw [h'',W.T_centre,Source.metres,mul_zero,add_zero]
    exact ⟨P.first.1,fun _ => rfl⟩
  rcases lt_trichotomy w (3/2) with h₃|h₃|h₃
  · have hz : deriv W.D (w+ -W.centre) = 0 := by
      refine shift_critical W.D_smooth ?_ hd
      filter_upwards [Icc_mem_nhds h'' h₃] with y hy
      rw [W.T_up hy,sub_eq_add_neg]
    rw [← sub_eq_add_neg] at hz
    rw [W.T_up ⟨h''.le,h₃.le⟩]
    have hh : w-W.centre ∈ Ioc 0 W.d := ⟨by linarith,by linarith⟩
    exact ⟨by_contra (fun hn => W.D_moves ⟨hh.1.le,hh.2⟩ hn hz),
      fun e => ((W.D_pos hh).ne' e).elim⟩
  · rw [h₃,W.T_up ⟨ho.2.2.2.1.le,le_rfl⟩,W.D_end (by linarith)]
    exact ⟨hM,fun e => (one_ne_zero e).elim⟩
  have he : W.T =ᶠ[𝓝 w] fun y => 2-rise (2-y) := by
    filter_upwards [le_mem_nhds h₃] with y hy using W.T_last hy
  have hn := (((rise_smooth.differentiable (by simp) (2-w)).hasDerivAt.comp w
    ((hasDerivAt_id' w).const_sub 2)).const_sub 2).deriv
  rw [he.deriv_eq] at hd
  have hzero := hn.symm.trans hd
  linarith [rise_speed (w := 2-w) (by linarith)]

end Cut

end Missing
