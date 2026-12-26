import Detours.Rivals

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour


open Real Ridge
namespace Waves

open Water.Last Water.Wrap Water.Spiral
namespace Route

variable {x y : ℝ}

theorem sine (x y : ℝ) : |sin x - sin y| ≤ |x-y| := by
  rw [Real.sin_sub_sin,abs_mul]
  apply (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := Real.abs_sin_le_abs (x := (x-y)/2)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  linarith

theorem cosine (x y : ℝ) : |cos x - cos y| ≤ |x-y| := by
  simpa only [Real.sin_add_pi_div_two,add_sub_add_right_eq_sub] using
    sine (x+π/2) (y+π/2)

theorem cis_le (x y : ℝ) : ‖cis x-cis y‖ ≤ 2*|x-y| := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re,Complex.sub_im,cis,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  linarith [cosine x y,sine x y]

def z (p : Plane) : ℂ := ⟨p.2,p.1⟩
def turnAt (p : Plane) : ℝ := (Wrap.band 0).phase (z p)
def place (p : Plane) := wrap.map.symm (across.map.symm p)

theorem place_ok (p : Plane) : across.map (wrap.map (place p)) = p := by
  simp only [place,Homeomorph.apply_symm_apply]

theorem place_eq (p : Plane) :
    place p = xy (cis (-turnAt p) * z p) := by
  change xy ((Wrap.band 0).undo (z p)) = _
  simp only [Ring.undo,band_c,hub,zero_add,sub_zero,turnAt]

theorem turn_bounds (p : Plane) : turnAt p ∈ Icc (0:ℝ) (4*π) := by
  rw [turnAt,Ring.phase]
  exact ⟨mul_nonneg (by positivity) (smoothTransition.nonneg _),
    mul_le_of_le_one_right (by positivity) (smoothTransition.le_one _)⟩

theorem turn_le {p q : Plane} (h : p.1^2+p.2^2 ≤ q.1^2+q.2^2) :
    turnAt p ≤ turnAt q := by
  have hz : ‖z p‖^2 ≤ ‖z q‖^2 := by
    rw [Hills.norm_formula,Hills.norm_formula]
    simp only [z]
    linarith
  simp only [turnAt,Ring.phase,band_c,hub,sub_zero]
  exact mul_le_mul_of_nonneg_left (smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub hz le_rfl) (Wrap.band 0).denom.le)) (by positivity)

theorem turn_cont : Continuous turnAt :=
  (Wrap.band 0).phase_smooth.continuous.comp (show Continuous z by
    change Continuous (fun p : Plane => xy.symm (p.2,p.1))
    exact xy.symm.continuous.comp (continuous_snd.prodMk continuous_fst))

theorem place_span (p q : Plane) (hq : |q.1| + |q.2| ≤ 2) :
    span (place p) (place q) ≤ 2*span p q + 8*|turnAt p - turnAt q| := by
  let a := cis (-turnAt p)
  let b := cis (-turnAt q)
  have ht : span (place p) (place q) ≤ 2*‖a*z p - b*z q‖ := by
    rw [place_eq,place_eq]
    change |(a*z p).re-(b*z q).re|+|(a*z p).im-(b*z q).im| ≤ _
    rw [← Complex.sub_re,← Complex.sub_im,two_mul]
    exact add_le_add (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
  have h₁ : ‖z p - z q‖ ≤ span p q := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [z,span,Complex.sub_re,Complex.sub_im];rw [add_comm]
  have h₂ : ‖z q‖ ≤ 2 := (Complex.norm_le_abs_re_add_abs_im _).trans (by
    simp only [z];rwa [add_comm])
  have h₃ : ‖a-b‖ ≤ 2*|turnAt p - turnAt q| := by
    simpa only [a,b,neg_sub_neg,abs_sub_comm (turnAt q)] using cis_le (-turnAt p) (-turnAt q)
  have hh := norm_add_le (a*(z p-z q)) ((a-b)*z q)
  rw [show a*(z p-z q)+(a-b)*z q = a*z p-b*z q by ring,norm_mul,norm_mul,
    show ‖a‖ = 1 from cis_norm _,one_mul] at hh
  linarith [mul_le_mul h₃ h₂ (norm_nonneg _) (by positivity)]

theorem core (hx : |x| ≤ 1/8) (hy : y ∈ Icc (0:ℝ) (1/64)) :
    place (x,y) = (y,x) := by
  apply wrap.map.injective
  have hu : wrap.map (y,x) = (y,x) := by
    apply atBand_fix (h := 0)
    apply Last.fixed
    let z : ℂ := xy.symm (y,x)
    have he : z.re = y := rfl
    have he' : z.im = x := rfl
    have ha := Hills.norm_formula z
    rw [he,he'] at ha
    change ‖z‖ ≤ 69/200
    have hi := abs_le.mp hx
    nlinarith [hy.1,hy.2,hi.1,hi.2]
  rw [place,Homeomorph.apply_symm_apply,hu]
  rfl

end Route
end Waves
end Detours
