import Water.Slope

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient
namespace Water
namespace Model
open MountainPasses

/-! The two potentials and exact control of the gradient. -/

def Y (ω : ℝ → ℝ) (t : ℝ) := evenU ω (4*t) / 16
def X (ω : ℝ → ℝ) (t : ℝ) := ∫ u in (0:ℝ)..t, phi ω (bend u)
def terrain (ω : ℝ → ℝ) (z : ℂ) := X ω z.re - Y ω z.im

variable {ω : ℝ → ℝ} {t u a b : ℝ}

@[simp] theorem Y_zero (ω : ℝ → ℝ) : Y ω 0 = 0 := by simp [Y]
@[simp] theorem X_zero (ω : ℝ → ℝ) : X ω 0 = 0 := by simp [X]
@[simp] theorem Y_neg (ω : ℝ → ℝ) (t : ℝ) : Y ω (-t) = Y ω t := by simp [Y]
@[simp] theorem X_neg (ω : ℝ → ℝ) (t : ℝ) : X ω (-t) = X ω t := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := t) (fun u => phi ω (bend u))
  simp only [bend_neg,phi_neg,intervalIntegral.integral_neg,neg_zero] at h
  rw [X,intervalIntegral.integral_symm,← h,neg_neg]
  rfl

theorem X_abs (ω : ℝ → ℝ) (t : ℝ) : X ω |t| = X ω t := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  rw [abs_of_nonpos ht,X_neg]

theorem Y_abs (ω : ℝ → ℝ) (t : ℝ) : Y ω |t| = Y ω t := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  rw [abs_of_nonpos ht,Y_neg]

variable (h : Modulus ω)
include h

theorem X_deriv (t : ℝ) : HasDerivAt (X ω) (phi ω (bend t)) t := by
  have hc := (phi_cont h).comp bend_cont
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem Y_deriv (t : ℝ) : HasDerivAt (Y ω) (phi ω t) t := by
  have hg := (h.even_deriv (4*t)).comp t ((hasDerivAt_id' t).const_mul 4)
  rw [phi,show oddSlope ω (4*t)/4 = oddSlope ω (4*t) * (4*1) / 16 by ring]
  exact hg.div_const 16

theorem X_c1 : ContDiff ℝ 1 (X ω) := by
  rw [contDiff_one_iff_deriv,show deriv (X ω) = fun t => phi ω (bend t)
    from funext fun t => (X_deriv h t).deriv]
  exact ⟨fun t => (X_deriv h t).differentiableAt,(phi_cont h).comp bend_cont⟩

theorem Y_c1 : ContDiff ℝ 1 (Y ω) := by
  rw [contDiff_one_iff_deriv,show deriv (Y ω) = phi ω from
    funext fun t => (Y_deriv h t).deriv]
  exact ⟨fun t => (Y_deriv h t).differentiableAt,phi_cont h⟩

theorem c1 : ContDiff ℝ 1 (terrain ω) :=
  ((X_c1 h).comp Complex.reCLM.contDiff).sub ((Y_c1 h).comp Complex.imCLM.contDiff)

theorem differential (z : ℂ) : fderiv ℝ (terrain ω) z =
    phi ω (bend z.re) • Complex.reCLM - phi ω z.im • Complex.imCLM := by
  have hx := (X_deriv h z.re).comp_hasFDerivAt (f := Complex.reCLM) z Complex.reCLM.hasFDerivAt
  have hy := (Y_deriv h z.im).comp_hasFDerivAt (f := Complex.imCLM) z Complex.imCLM.hasFDerivAt
  exact (hx.sub hy).fderiv

theorem control {z w : ℂ} (hd : dist z w ≤ 1) :
    ‖∇ (terrain ω) z - ∇ (terrain ω) w‖ ≤ ω (dist z w) := by
  rw [gradient,gradient,← map_sub,LinearIsometryEquiv.norm_map,differential h,differential h,
    sub_sub_sub_comm,← sub_smul,← sub_smul]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (dist_nonneg.trans (h.id_le ⟨dist_nonneg,hd⟩))
  intro v hv
  rw [dist_eq_norm] at hd ⊢
  rw [Real.norm_eq_abs]
  apply pairing h hv hd (i := phi ω (bend z.re) - phi ω (bend w.re))
    (j := phi ω z.im - phi ω w.im)
  · obtain ⟨a,ha,ha',ha''⟩ := phi_osc h (bend z.re) (bend w.re)
    refine ⟨a,ha,?_,ha''⟩
    rw [Complex.sub_re]
    exact ha'.trans (mul_le_mul_of_nonneg_left (bend_dist _ _) (by norm_num))
  rw [Complex.sub_im]
  exact phi_osc h _ _

theorem budget : Budget ω 1 (terrain ω) := by
  refine ⟨(c1 h).continuous.continuousOn,(c1 h).contDiffOn,?_⟩
  intro z _ w _ hd
  rw [one_mul]
  exact control h hd

theorem Y_strict : StrictMonoOn (Y ω) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (Y_c1 h).continuous.continuousOn
  intro x hx
  rw [interior_Ici] at hx
  rw [(Y_deriv h x).deriv]
  exact phi_pos h hx

theorem Y_nonneg (t : ℝ) : 0 ≤ Y ω t := by
  have hh := (Y_strict h).monotoneOn (left_mem_Ici (a := (0:ℝ)))
    (show |t| ∈ Ici 0 from abs_nonneg t) (abs_nonneg _)
  rwa [Y_zero,Y_abs] at hh

theorem Y_pos (ht : t ≠ 0) : 0 < Y ω t := by
  have hh := Y_strict h (left_mem_Ici (a := (0:ℝ))) (show |t| ∈ Ici 0 from abs_nonneg t)
    (abs_pos.mpr ht)
  rwa [Y_zero,Y_abs] at hh

theorem X_central (ht : |t| ≤ 1/8) : X ω t = Y ω t := by
  have he : Y ω t = ∫ u in (0:ℝ)..t, phi ω u := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => Y_deriv h u)
      ((phi_cont h).intervalIntegrable _ _),Y_zero,sub_zero]
  rw [X,he]
  apply intervalIntegral.integral_congr
  intro u hu
  have hl : |u| ≤ 1/8 := by
    rw [Set.mem_uIcc] at hu
    rcases hu with hu|hu <;> exact abs_le.mpr (by
      constructor <;> linarith [hu.1,hu.2,(abs_le.mp ht).1,(abs_le.mp ht).2])
  exact congrArg (phi ω) (bend_mid hl)

theorem X_side (ht : 1/8 ≤ t) : X ω t = 2*Y ω (1/8) - Y ω (t-1/4) := by
  have he : (∫ u in (1/8:ℝ)..t, phi ω (bend u)) = X ω t - X ω (1/8) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => X_deriv h u)
      (((phi_cont h).comp bend_cont).intervalIntegrable _ _)
  have he' : (∫ u in (1/8:ℝ)..t, phi ω (bend u)) =
      -(Y ω (t-1/4)) - -(Y ω (1/8-1/4)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => -Y ω (u-1/4)) _
      (((phi_cont h).comp bend_cont).intervalIntegrable _ _)
    intro u hu
    rw [uIcc_of_le ht] at hu
    rw [Function.comp_apply,bend_right hu.1,show (1:ℝ)/4-u = -(u-1/4) by ring,phi_neg]
    simpa only [mul_one,Function.comp_def] using
      ((Y_deriv h (u-1/4)).comp u ((hasDerivAt_id' u).sub_const (1/4))).neg
  rw [X_central h (t := 1/8) (by norm_num)] at he
  rw [show (1:ℝ)/8-1/4 = -(1/8) by norm_num,Y_neg] at he'
  linarith

theorem phi_const (ht : 1/4 ≤ t) : phi ω t = 1/4 := by
  have hm : clip (4*t) = 1 := min_eq_right (by
    apply le_trans _ (le_max_left (4*t) 0)
    linarith)
  have hn : clip (-(4*t)) = 0 := by simp [clip,max_eq_right (by linarith : -(4*t) ≤ 0)]
  rw [phi,oddSlope,hm,hn,h.zero,h.one,sub_zero]

theorem Y_increment (ha : 0 ≤ a) (hab : a ≤ b) (h' : a ≤ 1/4) :
    (b-a)*a ≤ Y ω b - Y ω a := by
  have hl (t : ℝ) (ht : t ∈ Icc a b) : a ≤ phi ω t := by
    rcases le_total (1/4) t with hh | hh
    · rw [phi_const h hh]; exact h'
    have ht' := ha.trans ht.1
    rw [phi_eq h ⟨ht',hh⟩]
    linarith [h.id_le (show 4*t ∈ Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩),ht.1]
  have hint : IntervalIntegrable (phi ω) volume a b := (phi_cont h).intervalIntegrable a b
  have he := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := a)) hint hl
  rwa [intervalIntegral.integral_const,smul_eq_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => Y_deriv h t) hint] at he

theorem Y_increment_far (ha : 1/8 ≤ a) (hab : a ≤ b) :
    (b-a)/8 ≤ Y ω b - Y ω a := by
  rcases le_total a (1/4) with h' | h'
  · exact le_trans (by nlinarith) (Y_increment h (by linarith) hab h')
  have hint : IntervalIntegrable (phi ω) volume a b := (phi_cont h).intervalIntegrable a b
  have he := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := (1:ℝ)/8))
    hint (fun t ht => by rw [phi_const h (h'.trans ht.1)]; norm_num)
  rw [intervalIntegral.integral_const,smul_eq_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => Y_deriv h t) hint] at he
  linarith

theorem Y_form (ht : t ∈ Icc (0:ℝ) (1/4)) :
    Y ω t = primitive ω (4*t) / 16 := by
  have hh : 0 ≤ 4*t := by linarith [ht.1]
  rw [Y,h.even_eq (by rw [abs_of_nonneg hh]; linarith [ht.2]),abs_of_nonneg hh]

theorem Y_large (ht : 1/2 ≤ t) : 2*Y ω (1/8) < Y ω t := by
  have h1 : Y ω (1/8) ≤ 1/32 := by
    rw [Y_form h (by norm_num)]
    linarith [h.primitive_le_id (show 4*(1/8:ℝ) ∈ Icc (0:ℝ) 1 by norm_num)]
  have h2 : 0 < Y ω (1/4) := Y_pos h (by norm_num)
  have h3 := Y_increment h (by norm_num) (show (1:ℝ)/4 ≤ t by linarith) le_rfl
  linarith

end Model
end Water
