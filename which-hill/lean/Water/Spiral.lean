import Water.Turn

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient ContDiff
namespace Water
namespace Spiral

def along (x y : ℂ) (t : ℝ) := x + (t:ℂ)*(y-x)

theorem along_continuous (x y : ℂ) : Continuous (along x y) := by unfold along;fun_prop
@[simp] theorem along_zero (x y : ℂ) : along x y 0 = x := by simp [along]
@[simp] theorem along_one (x y : ℂ) : along x y 1 = y := by simp [along]

variable {u v d x y c : ℂ} {t s θ : ℝ}

theorem along_dist (x y : ℂ) (ht : 0 ≤ t) :
    ‖along x y t-x‖ = t * ‖y-x‖ := by
  rw [along,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]

theorem aligned (hd : d ≠ 0) (hv : ‖v‖ = 1)
    (he : (u / d).arg + θ = 2*π + (v / d).arg) :
    cis θ * u = (‖u‖:ℂ)*v := by
  have hu : (‖u/d‖:ℂ) * cis (u/d).arg = u/d := Complex.norm_mul_exp_arg_mul_I _
  have hv' : (‖v/d‖:ℂ) * cis (v/d).arg = v/d := Complex.norm_mul_exp_arg_mul_I _
  have hp : (‖u/d‖:ℂ) = (‖u‖:ℂ)*‖v/d‖ := by
    rw [Complex.norm_div,Complex.norm_div,hv,Complex.ofReal_div,Complex.ofReal_div,
      Complex.ofReal_one,mul_one_div]
  apply (div_left_inj' hd).mp
  rw [mul_div_assoc,mul_div_assoc,← hu,← hv']
  calc
    _ = (‖u/d‖:ℂ) * cis ((u/d).arg + θ) := by rw [cis_add]; ring
    _ = _ := by rw [he,cis_add,cis_two,one_mul,hp,mul_assoc]

theorem along_coord (hne : y-x ≠ 0) (t : ℝ) :
    (along x y t-c)/(y-x) = (x-c)/(y-x) + (t:ℂ) := by
  unfold along
  field_simp
  ring

theorem positive_half (ht : 0 ≤ t) (hu : ‖u‖ < ‖u+(t:ℂ)‖) : 0 < (u+(t:ℂ)).re := by
  have hs : ‖u‖^2 < ‖u+(t:ℂ)‖^2 := by nlinarith [norm_nonneg u]
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero] at hs
  rw [Complex.add_re,Complex.ofReal_re]
  by_contra! hn
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hn ht,sq_nonneg t]

theorem outward (hne : y-x ≠ 0) (ht : 0 ≤ t)
    (hr : ‖x-c‖ < ‖along x y t-c‖) (hs : t ≤ s) :
    0 < ((along x y s-c)/(y-x)).re := by
  have hh : ‖(x-c)/(y-x)‖ < ‖(along x y t-c)/(y-x)‖ := by
    rw [Complex.norm_div,Complex.norm_div]
    exact div_lt_div_of_pos_right hr (norm_pos_iff.mpr hne)
  rw [along_coord hne] at hh
  have hpos := positive_half ht hh
  rw [along_coord hne,Complex.add_re,Complex.ofReal_re]
  rw [Complex.add_re,Complex.ofReal_re] at hpos
  linarith

namespace Ring

variable (A : Ring)

/-- Any segment from the inner disc to the exterior meets the preimage
of the chosen straight radius. No area or path theorem is used. -/
theorem screen (hx : ‖x-A.c‖ < A.p) (hy : A.q ≤ ‖y-A.c‖) (hv : ‖v‖ = 1) :
    ∃ t ∈ Ioo (0:ℝ) 1, ‖along x y t-A.c‖ ∈ Ioo A.p A.q ∧
      A.turn (along x y t) = A.c + (‖along x y t-A.c‖:ℂ)*v := by
  have hne : y-x ≠ 0 := by
    intro hh
    rw [sub_eq_zero.mp hh] at hy
    linarith [A.lt]
  let h : ℝ → ℝ := fun u => ‖along x y u-A.c‖
  have hc : Continuous h := ((along_continuous x y).sub continuous_const).norm
  have hl : h 0 < A.p := by simpa [h] using hx
  have hh : A.q ≤ h 1 := by simpa [h] using hy
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show A.p ∈ Icc (h 0) (h 1) from ⟨hl.le,A.lt.le.trans hh⟩)
  have hp : 0 < t := ht.1.lt_of_ne (by intro eq;rw [eq] at hl;linarith)
  let w (s : ℝ) := (along x y s-A.c)/(y-x)
  have hw : Continuous w :=
    ((along_continuous x y).sub continuous_const).div_const _
  have hw' : ContinuousOn (fun s => (w s).arg) (Icc t 1) := by
    intro s hs
    have hs' : w s ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (outward hne ht.1 (hx.trans_eq he.symm) hs.1))
    exact ((Complex.continuousAt_arg hs').comp hw.continuousAt).continuousWithinAt
  have ha := hw'.add (A.phase_smooth.continuous.comp (along_continuous x y)).continuousOn
  have hm : 2*π + (v/(y-x)).arg ∈ Icc
      ((w t).arg + A.phase (along x y t)) ((w 1).arg + A.phase (along x y 1)) := by
    rw [A.phase_inner he.le,A.phase_outer hh]
    constructor
    · linarith [Complex.arg_le_pi (w t),Complex.neg_pi_lt_arg (v/(y-x))]
    linarith [Complex.neg_pi_lt_arg (w 1),Complex.arg_le_pi (v/(y-x))]
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc ht.2 ha hm
  change (w s).arg + A.phase (along x y s) = _ at hs'
  have hlow : A.p < ‖along x y s-A.c‖ := by
    by_contra! hle
    rw [A.phase_inner hle] at hs'
    linarith [Complex.arg_le_pi (w s),Complex.neg_pi_lt_arg (v/(y-x))]
  have hhigh : ‖along x y s-A.c‖ < A.q := by
    by_contra! hge
    rw [A.phase_outer hge] at hs'
    linarith [Complex.neg_pi_lt_arg (w s),Complex.arg_le_pi (v/(y-x))]
  refine ⟨s,⟨hp.trans_le hs.1,hs.2.lt_of_ne ?_⟩,⟨hlow,hhigh⟩,?_⟩
  · intro heq
    rw [heq,along_one] at hhigh
    exact hhigh.not_ge hy
  rw [turn,aligned hne hv hs']

end Ring
end Spiral
end Water
