import Missing.Clocks

/-! Read the two clocks. The first inverse is used only where it is
regular. The second rise is a sum of two smooth truncations at the join. -/

noncomputable section
open Filter MeasureTheory Set Topology Real Paired
open scoped ContDiff

namespace Missing

namespace Cut
variable {E : Set ℝ} {P : Plan E} (W : Cut P) {u v w : ℝ}

def C (w : ℝ) : ℝ :=
  if w < 0 then w/P.k else if W.τ ≤ w then W.z
  else P.h (Function.invFunOn W.t (Icc 0 (1/2)) w)

theorem C_end (hw : W.τ ≤ w) : W.C w = W.z := by
  rw [C,if_neg (not_lt.mpr (W.τpos.le.trans hw)),if_pos hw]

theorem C_read (hu : 0 ≤ u) : W.C (W.t u) = P.h (min u W.r) := by
  rcases lt_or_ge u W.r with h|h
  · have hm : u ∈ Icc (0:ℝ) (1/2) := ⟨hu,h.le.trans W.hr.2⟩
    have ht : W.t u < W.τ := W.t_strict hm ⟨W.hr.1.le,W.hr.2⟩ h
    rw [C,if_neg (not_lt.mpr (W.t_range _).1),if_neg ht.not_ge,
      W.t_strict.injOn.leftInvOn_invFunOn hm,min_eq_left h.le]
  rw [W.C_end (W.t_mono h),z,min_eq_right h]

theorem t_onto (hw : w ∈ Icc 0 W.τ) : ∃ u ∈ Icc 0 W.r, W.t u = w := by
  exact intermediate_value_Icc W.hr.1.le W.t_smooth.continuous.continuousOn
    (show w ∈ Icc (W.t 0) (W.t W.r) from ⟨W.t_zero.trans_le hw.1,hw.2⟩)

theorem C_at (hu : u ∈ Icc 0 W.r) : W.C (W.t u) = P.h u := by
  rw [W.C_read hu.1,min_eq_left hu.2]

theorem C_zero : W.C 0 = 0 :=
  (congrArg W.C W.t_zero.symm).trans ((W.C_at (show (0 : ℝ) ∈ Icc 0 W.r from ⟨le_rfl,W.hr.1.le⟩)).trans
    (P.start 0 le_rfl))

theorem tp : 0 < W.t W.p := W.t_zero.symm.trans_lt
  (W.t_strict (by norm_num) ⟨W.hp.1.le,W.hp.2.le.trans W.hr.2⟩ W.hp.1)

theorem C_line (hw : w ≤ W.t W.p) : W.C w = w/P.k := by
  rcases lt_or_ge w 0 with h|h
  · rw [C,if_pos h]
  obtain ⟨u,hu,rfl⟩ := W.t_onto ⟨h,hw.trans (W.t_mono W.hp.2.le)⟩
  have hp : u ≤ W.p := (W.t_strict.le_iff_le
    ⟨hu.1,hu.2.trans W.hr.2⟩ ⟨W.hp.1.le,W.hp.2.le.trans W.hr.2⟩).mp hw
  rw [W.C_at hu,W.t_initial hp,mul_div_cancel_left₀ _ P.kpos.ne']

theorem C_smooth : ContDiff ℝ ∞ W.C := by
  apply contDiff_iff_contDiffAt.mpr
  intro w
  rcases lt_or_ge w (W.t W.p) with h|h
  · apply ((contDiff_id.div_const P.k).contDiffAt (x := w)).congr_of_eventuallyEq
    filter_upwards [ge_mem_nhds h] with b hb using W.C_line hb
  rcases lt_or_ge W.τ w with he|he
  · apply (contDiffAt_const (c := W.z)).congr_of_eventuallyEq
    filter_upwards [le_mem_nhds he] with b hb using W.C_end hb
  obtain ⟨u,hu,rfl⟩ := W.t_onto ⟨W.tp.le.trans h,he⟩
  have hp : W.p ≤ u := (W.t_strict.le_iff_le
    ⟨W.hp.1.le,W.hp.2.le.trans W.hr.2⟩ ⟨hu.1,hu.2.trans W.hr.2⟩).mp h
  refine read_smooth W.t_smooth.contDiffAt (W.t_speed hp hu.2).ne' W.capped.contDiffAt ?_
  filter_upwards [le_mem_nhds (W.hp.1.trans_le hp)] with b hb using W.C_read hb

theorem C_range (hw : w ∈ Icc 0 W.τ) : W.C w ∈ Icc 0 W.z := by
  obtain ⟨u,hu,rfl⟩ := W.t_onto hw
  rw [W.C_at hu]
  exact ⟨(P.toSource.range u).1,P.mono hu.2⟩

theorem C_moves (hw : w ∈ Ioo 0 W.τ) (hn : P.metres (W.C w) ∉ E) :
    deriv W.C w ≠ 0 := by
  obtain ⟨u,hu,rfl⟩ := W.t_onto (Ioo_subset_Icc_self hw)
  have h1 : 0 < u := lt_of_not_ge fun h => hw.1.not_ge ((W.t_mono h).trans_eq W.t_zero)
  have h2 : u < W.r := lt_of_not_ge fun h => hw.2.not_ge (W.t_mono h)
  rw [W.C_at hu] at hn
  refine read_speed (W.t_smooth.differentiable (by simp) u)
    (W.C_smooth.differentiable (by simp) _) ?_ (P.moves u ⟨hu.1,hu.2.trans W.hr.2⟩ hn).ne'
  filter_upwards [Icc_mem_nhds h1 h2] with b hb using W.C_at hb

def D (w : ℝ) :=
  P.h (min (Function.invFun W.spare w) W.r) + P.h (max (w+W.τ) W.r) - W.z

theorem spare_inv_smooth : ContDiff ℝ ∞ (Function.invFun W.spare) := by
  apply contDiff_iff_contDiffAt.mpr
  intro w
  obtain ⟨u,rfl⟩ := W.spare_onto w
  exact read_smooth W.spare_smooth.contDiffAt (W.spare_speed u).ne'
    (contDiffAt_id (x := u))
    (Eventually.of_forall (Function.leftInverse_invFun W.spare_strict.injective))

theorem D_smooth : ContDiff ℝ ∞ W.D :=
  ((W.capped.comp W.spare_inv_smooth).add
    (W.floored.comp (contDiff_id.add contDiff_const))).sub contDiff_const

theorem D_read (u : ℝ) : W.D (W.vtime u) = P.h u := by
  have h := Function.leftInverse_invFun W.spare_strict.injective
  rcases le_total u W.r with hu|hu
  · have ht : W.spare u + W.τ ≤ W.r := by
      have hp : W.spare u ≤ W.r-W.τ := W.spare_strict.monotone hu
      linarith
    rw [W.v_before hu,D,h u,min_eq_left hu,max_eq_right ht,z,add_sub_cancel_right]
  have hinv : W.r ≤ Function.invFun W.spare (W.vtime u) := by
    rw [← W.spare_strict.le_iff_le,Function.rightInverse_invFun W.spare_onto,
      W.v_after hu,spare,← τ]
    linarith
  rw [D,min_eq_right hinv,W.v_after hu,sub_add_cancel,max_eq_left hu,z,add_sub_cancel_left]

theorem v_onto (hw : w ∈ Icc 0 W.d) : ∃ u ∈ Icc (0:ℝ) (1/2), W.vtime u = w :=
  intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/2) W.v_cont.continuousOn
    (show w ∈ Icc (W.vtime 0) (W.vtime (1/2)) by rwa [W.v_zero,W.v_half])

theorem D_start (hw : w ≤ 0) : W.D w = 0 := by
  have ht : W.vtime w = w := by
    rw [W.v_before (hw.trans W.hr.1.le),spare, W.t_initial (hw.trans W.hp.1.le),
      P.start _ hw,mul_zero,sub_zero]
  exact (congrArg W.D ht.symm).trans ((W.D_read w).trans (P.start w hw))

theorem D_end (hw : W.d ≤ w) : W.D w = 1 := by
  have hv : 1/2 ≤ w+W.τ := by unfold d at hw; linarith
  have he : W.vtime (w+W.τ) = w := by rw [W.v_after (W.hr.2.trans hv),add_sub_cancel_right]
  exact (congrArg W.D he.symm).trans ((W.D_read _).trans (P.finish _ hv))

theorem D_range (hw : w ∈ Icc 0 W.d) : W.D w ∈ Icc (0:ℝ) 1 := by
  obtain ⟨u,_,rfl⟩ := W.v_onto hw
  rw [W.D_read]
  exact P.toSource.range _

theorem D_pos (hw : w ∈ Ioc 0 W.d) : 0 < W.D w := by
  obtain ⟨u,hu,rfl⟩ := W.v_onto ⟨hw.1.le,hw.2⟩
  rw [W.D_read]
  exact P.toSource.pos (W.v_strict.lt_iff_lt.mp (W.v_zero.trans_lt hw.1)) hu.2

theorem D_moves (hw : w ∈ Icc 0 W.d) (hn : P.metres (W.D w) ∉ E) :
    deriv W.D w ≠ 0 := by
  obtain ⟨u,hu,rfl⟩ := W.v_onto hw
  rw [W.D_read] at hn
  have hf : DifferentiableAt ℝ W.vtime u := by
    rcases lt_trichotomy u W.r with h|h|h
    · apply (W.spare_smooth.differentiable (by simp) u).congr_of_eventuallyEq
      filter_upwards [ge_mem_nhds h] with b hb using W.v_before hb
    · exact (hn (h.symm ▸ W.retained)).elim
    apply ((differentiableAt_id (x := u)).sub_const W.τ).congr_of_eventuallyEq
    filter_upwards [le_mem_nhds h] with b hb using W.v_after hb
  exact read_speed hf (W.D_smooth.differentiable (by simp) _)
    (Eventually.of_forall W.D_read) (P.moves u hu hn).ne'

end Cut

end Missing
