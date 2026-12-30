import Missing.Read

/-! Equality of cumulative lengths gives equality on all Borel sets, including
null sets of heights. No absolute continuity of the height distribution. -/

noncomputable section
open Filter MeasureTheory Set Topology Real Paired
open scoped ContDiff

namespace Missing

open scoped ENNReal

def below (F : ℝ → ℝ) (a b z : ℝ) := volume.real (Icc a b ∩ F ⁻¹' Iic z)

variable {F G : ℝ → ℝ} {a b c v z u : ℝ}

theorem below_of_cut (hu : u ∈ Icc a b)
    (he : ∀ x ∈ Icc a b, F x ≤ z ↔ x ≤ u) : below F a b z = u-a := by
  have h : Icc a b ∩ F ⁻¹' Iic z = Icc a u := by
    ext x
    constructor
    · rintro ⟨hx,hz⟩
      exact ⟨hx.1,(he x hx).mp hz⟩
    intro hx
    have h' : x ∈ Icc a b := ⟨hx.1,hx.2.trans hu.2⟩
    exact ⟨h',(he x h').mpr hx.2⟩
  rw [below,h,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hu.1)]

theorem below_all (hab : a ≤ b) (he : ∀ x ∈ Icc a b, F x ≤ z) :
    below F a b z = b-a :=
  below_of_cut ⟨hab,le_rfl⟩ (fun x hx => iff_of_true (he x hx) hx.2)

theorem below_none (he : ∀ x ∈ Icc a b, z < F x) : below F a b z = 0 := by
  have h : Icc a b ∩ F ⁻¹' Iic z = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun x hx => (he x hx.1).not_ge hx.2)
  rw [below,h,measureReal_empty]

theorem below_join (hf : Continuous F) (hab : a ≤ b) (hbc : b ≤ c) (z : ℝ) :
    below F a c z = below F a b z + below F b c z := by
  unfold below
  rw [← Icc_union_Icc_eq_Icc hab hbc,union_inter_distrib_right]
  refine measureReal_union₀
    ((measurableSet_Icc.inter (hf.measurable measurableSet_Iic)).nullMeasurableSet) ?_ ?_ ?_
  · apply measure_mono_null _ (measure_singleton b)
    rintro x ⟨hx,hx'⟩
    exact hx.1.2.antisymm hx'.1.1
  · exact ne_top_of_le_ne_top isCompact_Icc.measure_ne_top (measure_mono inter_subset_left)
  exact ne_top_of_le_ne_top isCompact_Icc.measure_ne_top (measure_mono inter_subset_left)

theorem below_change {φ : ℝ → ℝ} {a' b' : ℝ} (hp : MeasurePreserving φ volume volume)
    (hf : Continuous F) (hi : ∀ x, x ∈ Icc a' b' ↔ φ x ∈ Icc a b)
    (he : ∀ x ∈ Icc a' b', G x = F (φ x)) (z : ℝ) :
    below G a' b' z = below F a b z := by
  have ht : Icc a' b' ∩ G ⁻¹' Iic z = φ ⁻¹' (Icc a b ∩ F ⁻¹' Iic z) := by
    ext x
    simp only [mem_inter_iff,mem_preimage]
    rw [← hi x]
    exact and_congr_right (fun hx => by rw [he _ hx])
  rw [below,below,ht,Measure.real_def,Measure.real_def,hp.measure_preimage
    (measurableSet_Icc.inter (hf.measurable measurableSet_Iic)).nullMeasurableSet]

theorem flip_preserves (c : ℝ) :
    MeasurePreserving (fun x : ℝ => c-x) volume volume := by
  simp only [sub_eq_add_neg]
  exact (measurePreserving_add_left volume c).comp (Measure.measurePreserving_neg volume)

namespace Cut
variable {E : Set ℝ} {P : Plan E} (W : Cut P) {u v w : ℝ}

theorem C_length (hu : u ∈ Icc (0:ℝ) (1/2)) :
    below W.C 0 W.τ (P.h u) = W.t (min u W.r) := by
  have hcut : min u W.r ∈ Icc (0:ℝ) W.r := ⟨le_min hu.1 W.hr.1.le,min_le_right ..⟩
  have ht : W.t (min u W.r) ∈ Icc 0 W.τ :=
    ⟨(W.t_range _).1,W.t_mono hcut.2⟩
  rw [← sub_zero (W.t (min u W.r))]
  apply below_of_cut ht
  intro w hw
  obtain ⟨x,hx,rfl⟩ := W.t_onto hw
  have hx' : x ∈ Icc (0:ℝ) (1/2) := ⟨hx.1,hx.2.trans W.hr.2⟩
  rw [W.C_at hx, P.strict.le_iff_le hx' hu, W.t_strict.le_iff_le hx'
    ⟨hcut.1,hcut.2.trans W.hr.2⟩,le_min_iff,and_iff_left hx.2]

theorem D_length (hu : u ∈ Icc (0:ℝ) (1/2)) :
    below W.D 0 W.d (P.h u) = W.vtime u := by
  have ht : W.vtime u ∈ Icc 0 W.d :=
    ⟨W.v_zero.symm.trans_le (W.v_strict.monotone hu.1),
      (W.v_strict.monotone hu.2).trans_eq W.v_half⟩
  rw [← sub_zero (W.vtime u)]
  apply below_of_cut ht
  intro w hw
  obtain ⟨x,hx,rfl⟩ := W.v_onto hw
  rw [W.D_read, P.strict.le_iff_le hx hu,W.v_strict.le_iff_le]

/-- Cumulative length at every real threshold, not just at a retained height. -/
theorem split_length (y : ℝ) :
    below W.C 0 W.τ y + below W.D 0 W.d y = below P.h 0 (1/2) y := by
  rcases lt_or_ge y 0 with h|h
  · rw [below_none (F := W.C) (fun _ hw => h.trans_le (W.C_range hw).1),
      below_none (F := W.D) (fun _ hw => h.trans_le (W.D_range hw).1),
      below_none (F := P.h) (fun x _ => h.trans_le (P.toSource.range x).1),add_zero]
  rcases le_or_gt y 1 with hy|hy
  · obtain ⟨u,hu,rfl⟩ := intermediate_value_Icc
      (by norm_num : (0:ℝ) ≤ 1/2) P.smooth.continuous.continuousOn
      (show y ∈ Icc (P.h 0) (P.h (1/2)) by
        rw [P.start _ le_rfl,P.finish _ le_rfl]; exact ⟨h,hy⟩)
    rw [W.C_length hu,W.D_length hu,W.balance]
    symm
    simpa only [sub_zero] using below_of_cut (F := P.h) (z := P.h u) hu
      (fun _ hx => P.strict.le_iff_le hx hu)
  rw [below_all W.τpos.le (fun _ hw => (W.C_range hw).2.trans (W.zle.trans hy.le)),
    below_all W.dpos.le (fun _ hw => (W.D_range hw).2.trans hy.le),
    below_all (by norm_num : (0:ℝ) ≤ 1/2) (fun x _ => (P.toSource.range x).2.trans hy.le),d]
  ring

end Cut

end Missing
