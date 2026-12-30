import Missing.Profiles

/-! Fixed law of both profiles added together. -/

noncomputable section
open Filter MeasureTheory Set Topology Real Paired
open scoped ContDiff

namespace Missing

open scoped ENNReal
def lineLaw (G : ℝ → ℝ) (a b : ℝ) := Measure.map G (volume.restrict (Icc a b))

instance line_finite (F : ℝ → ℝ) (a b : ℝ) : IsFiniteMeasure (lineLaw F a b) := by
  haveI : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
  exact Measure.isFiniteMeasure_map _ _

theorem line_cdf {F : ℝ → ℝ} (hF : Continuous F) (a b z : ℝ) :
    (lineLaw F a b).real (Iic z) = below F a b z := by
  rw [lineLaw,Measure.real_def,Measure.map_apply hF.measurable measurableSet_Iic,
    Measure.restrict_apply' measurableSet_Icc,inter_comm]
  rfl

namespace Cut
variable {E : Set ℝ} {P : Plan E} (W : Cut P) {u v w : ℝ}

theorem R_length (y : ℝ) : below W.R (-1) 1 y =
    2*(below W.N (-1) (-W.τ) y + below W.C 0 W.τ y) := by
  have hn : -1 ≤ -W.τ := by linarith [W.τle,P.ksmall]
  have ht := W.τpos
  have he : below W.R 0 1 y = below W.R (-1) 0 y := by
    apply below_change (flip_preserves 0) W.R_smooth.continuous
    · intro v
      simp only [mem_Icc]
      constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
    intro v _
    rw [zero_sub,W.R_even]
  have hl : below W.R (-1) (-W.τ) y = below W.N (-1) (-W.τ) y := by
    apply below_change (MeasurePreserving.id volume) W.N_smooth.continuous (fun _ => Iff.rfl)
    intro v hv
    rw [W.R_left (by linarith [hv.2]),W.up_low hv.2,id_eq]
  have hr : below W.R (-W.τ) 0 y = below W.C 0 W.τ y := by
    apply below_change (measurePreserving_add_right volume W.τ) W.C_smooth.continuous
    · intro v
      simp only [mem_Icc]
      constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
    intro v hv
    rw [W.R_left hv.2,W.up_high hv.1]
  rw [below_join W.R_smooth.continuous (by norm_num : (-1:ℝ) ≤ 0) (by norm_num),
    he,below_join W.R_smooth.continuous hn (by linarith),hl,hr]
  ring

theorem T_length (y : ℝ) : below W.T (-1) 2 y =
    below W.J (-1) (2*W.τ) y + below rise 0 (1/2) y + 2*below W.D 0 W.d y +
      below (fun x => 2-rise (2-x)) (3/2) 2 y := by
  have ho := W.order
  have hj : W.joint = 2*W.τ+1/2 := rfl
  have h₁ := W.joint_eq
  have h₂ := W.finish_eq
  have hl : below W.T (-1) (2*W.τ) y = below W.J (-1) (2*W.τ) y :=
    below_change (MeasurePreserving.id volume) W.J_smooth.continuous
      (fun _ => Iff.rfl) (fun _ h => W.T_low h.2) _
  have hf : below W.T (2*W.τ) W.joint y = below rise 0 (1/2) y := by
    apply below_change (measurePreserving_add_right volume (-(2*W.τ))) rise_smooth.continuous
    · intro v
      simp only [mem_Icc]
      constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
    intro v hv
    rw [W.T_first hv,sub_eq_add_neg]
  have hd : below W.T W.joint W.centre y = below W.D 0 W.d y := by
    apply below_change (flip_preserves W.centre) W.D_smooth.continuous
    · intro v
      simp only [mem_Icc]
      constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
    exact fun _ h => W.T_down h
  have hu : below W.T W.centre (3/2) y = below W.D 0 W.d y := by
    apply below_change (measurePreserving_add_right volume (-W.centre)) W.D_smooth.continuous
    · intro v
      simp only [mem_Icc]
      constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
    intro v hv
    rw [W.T_up hv,sub_eq_add_neg]
  have ha : below W.T (3/2) 2 y = below (fun x => 2-rise (2-x)) (3/2) 2 y :=
    below_change (MeasurePreserving.id volume)
      (continuous_const.sub (rise_smooth.continuous.comp (continuous_const.sub continuous_id)))
      (fun _ => Iff.rfl) (fun _ h => W.T_last h.1) _
  have hc := W.T_smooth.continuous
  rw [below_join hc ho.1.le (by linarith),hl,
    below_join hc ho.2.1.le (by linarith),hf,
    below_join hc ho.2.2.1.le (by linarith),hd,
    below_join hc ho.2.2.2.1.le (by linarith),hu,ha]
  ring

theorem neg_length (y : ℝ) :
    2*below W.N (-1) (-W.τ) y + below W.J (-1) (2*W.τ) y =
      2*P.A (max (-1) (min y 0)) + max (-1) (min y 0) + 3 := by
  have hh := W.τpos
  have hk := W.τle.trans (mul_le_mul_of_nonneg_left P.ksmall (by norm_num))
  rcases lt_or_ge y (-1) with h|h
  · have hN : ∀ w ∈ Icc (-1) (-W.τ), y < W.N w :=
      fun _ hw => h.trans_le (W.le_N.mpr (W.a_lo.trans_le hw.1))
    have hJ : ∀ w ∈ Icc (-1) (2*W.τ), y < W.J w :=
      fun _ hw => h.trans_le (W.le_J.mpr (W.b_lo.trans_le hw.1))
    rw [below_none hN,below_none hJ,min_eq_left (by linarith : y ≤ 0),
      max_eq_left h.le,P.A_start (by norm_num)]
    norm_num
  rcases le_or_gt y 0 with h'|h'
  · have ha : W.a y ∈ Icc (-1) (-W.τ) :=
      ⟨W.a_lo.symm.trans_le (W.a_strict.monotone h),(W.a_strict.monotone h').trans_eq W.a_hi⟩
    have hb : W.b y ∈ Icc (-1) (2*W.τ) :=
      ⟨W.b_lo.symm.trans_le (W.b_strict.monotone h),(W.b_strict.monotone h').trans_eq W.b_hi⟩
    rw [below_of_cut ha (fun _ _ => W.N_le),below_of_cut hb (fun _ _ => W.J_le),
      min_eq_left h',max_eq_right h]
    linarith [W.below_balance y]
  have hN : ∀ w ∈ Icc (-1) (-W.τ), W.N w ≤ y :=
    fun _ hw => (W.N_le.mpr (hw.2.trans_eq W.a_hi.symm)).trans h'.le
  have hJ : ∀ w ∈ Icc (-1) (2*W.τ), W.J w ≤ y :=
    fun _ hw => (W.J_le.mpr (hw.2.trans_eq W.b_hi.symm)).trans h'.le
  rw [below_all (by linarith) hN,below_all (by linarith) hJ,min_eq_right h'.le,
    max_eq_right (by norm_num),P.A_end (by norm_num)]
  ring

theorem lengths_equal (V : Cut P) (y : ℝ) :
    below W.R (-1) 1 y + below W.T (-1) 2 y = below V.R (-1) 1 y + below V.T (-1) 2 y := by
  rw [W.R_length,W.T_length,V.R_length,V.T_length]
  linarith only [W.neg_length y, V.neg_length y, W.split_length y, V.split_length y]

/-- Section 6. The full Borel measures agree, without a regularity assumption
on an inverse density. -/
theorem profiles_equal (V : Cut P) :
    lineLaw W.R (-1) 1 + lineLaw W.T (-1) 2 =
      lineLaw V.R (-1) 1 + lineLaw V.T (-1) 2 := by
  apply Measure.ext_of_Iic
  intro y
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  simp only [Measure.add_apply,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ← Measure.real_def]
  rw [line_cdf W.R_smooth.continuous,line_cdf W.T_smooth.continuous,
    line_cdf V.R_smooth.continuous,line_cdf V.T_smooth.continuous,W.lengths_equal V]

end Cut

end Missing
