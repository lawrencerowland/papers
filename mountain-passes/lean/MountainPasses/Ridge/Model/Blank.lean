import MountainPasses.Ridge.Model.Diameter

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal ComplexConjugate
namespace MountainPasses.Ridge

variable {n : ℕ} {i : Fin (n+1)} {j : Fin n} {k l : ℕ} {x y : ℝ} {z : ℂ}
variable {b : Fin n → ℝ}

def taper (s : ℝ) := smoothTransition (2-256*s)
def bed (x : ℝ) := base*(1-x^2)
def fibre (b : Fin n → ℝ) (x t : ℝ) :=
  bed x - base*t + taper (x^2+t)*(middle b x-bed x)
def blank (b : Fin n → ℝ) (z : ℂ) := fibre b z.re (z.im^2)
def spine (b : Fin n → ℝ) (x : ℝ) := blank b x

theorem taper_sm : ContDiff ℝ ∞ taper :=
  smoothTransition.contDiff.comp (f := fun x => 2-256*x) (by fun_prop)

theorem taper_zero (h : 1/128 ≤ x) : taper x = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)
theorem taper_one (h : x ≤ 1/256) : taper x = 1 :=
  smoothTransition.one_of_one_le (by linarith)
theorem taper_range (x) : taper x ∈ Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
theorem taper_anti : Antitone taper := fun _ _ h => smoothTransition.monotone (by linarith)
theorem taper_d : HasDerivAt taper (deriv taper x) x := (taper_sm.differentiable (by simp) _).hasDerivAt

theorem bed_sm : ContDiff ℝ ∞ bed := by unfold bed;fun_prop
theorem bed_d (x) : HasDerivAt bed (-2*base*x) x := by
  convert ((((hasDerivAt_id' x).pow 2).const_sub 1).const_mul base) using 1
  ring

theorem lift_pos (hb : Low b) (hx : |x| ≤ 1) : 0 < middle b x-bed x := by
  unfold bed base
  linarith [middle_large hb hx,sq_nonneg x]

theorem blank_sm (b : Fin n → ℝ) : ContDiff ℝ ∞ (blank b) := by
  have ht := taper_sm
  have hb := bed_sm
  have hm := middle_sm b
  have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  unfold blank fibre
  fun_prop

theorem spine_sm (b : Fin n → ℝ) : ContDiff ℝ ∞ (spine b) :=
  (blank_sm b).comp Complex.ofRealCLM.contDiff

theorem norm_xy (z : ℂ) : ‖z‖^2 = z.re^2+z.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]

theorem blank_formula (b : Fin n → ℝ) (z) :
    blank b z = base*(1-‖z‖^2)+taper (‖z‖^2)*(middle b z.re-bed z.re) := by
  rw [norm_xy,blank,fibre]
  unfold bed
  ring

theorem blank_far (b : Fin n → ℝ) (hz : 1/128 ≤ ‖z‖^2) :
    blank b z = base*(1-‖z‖^2) := by
  rw [blank_formula,taper_zero hz,zero_mul,add_zero]

theorem blank_near (b : Fin n → ℝ) (hz : ‖z‖^2 ≤ 1/256) :
    blank b z = middle b z.re - base*z.im^2 := by
  rw [blank_formula,taper_one hz,norm_xy,bed]
  ring

theorem spine_eq (b : Fin n → ℝ) (x) : spine b x = bed x+taper (x^2)*(middle b x-bed x) := by
  simp [spine,blank,fibre]

theorem spine_near (b : Fin n → ℝ) (hx : |x| < 1/16) :
    spine b =ᶠ[𝓝 x] middle b := by
  filter_upwards [continuousAt_id.abs.preimage_mem_nhds (gt_mem_nhds hx)] with t ht
  have hh : |t| < 1/16 := ht
  have he : t^2 ≤ 1/256 := by nlinarith [sq_abs t,abs_nonneg t]
  rw [spine_eq,taper_one he]
  ring

theorem spine_far (b : Fin n → ℝ) (hx : 1/8 ≤ |x|) : spine b =ᶠ[𝓝 x] bed := by
  have hh : 1/128 < x^2 := by nlinarith [sq_abs x]
  filter_upwards [(continuousAt_id.pow 2).preimage_mem_nhds (lt_mem_nhds hh)] with t ht
  rw [spine_eq,taper_zero (show 1/128 ≤ t^2 from le_of_lt ht),zero_mul,add_zero]

theorem blank_base (hb : Low b) (z) : base*(1-‖z‖^2) ≤ blank b z := by
  rcases le_or_gt (1/128) (‖z‖^2) with h|h
  · exact (blank_far b h).ge
  have hl : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans (by nlinarith)
  rw [blank_formula]
  exact le_add_of_nonneg_right (mul_nonneg (taper_range _).1 (lift_pos hb hl).le)

theorem blank_conj (b : Fin n → ℝ) (z) : blank b (conj z) = blank b z := by
  simp [blank]

theorem fibre_sm (b : Fin n → ℝ) (x) : ContDiff ℝ ∞ (fibre b x) := by
  have ht := taper_sm
  unfold fibre
  fun_prop

theorem fibre_d (hb : Low b) {t : ℝ} (ht : 0 ≤ t) : deriv (fibre b x) t < 0 := by
  by_cases hx : |x| ≤ 1
  · have h1 := (((hasDerivAt_id' t).const_mul base).const_sub (bed x)).add
      ((taper_d.comp t ((hasDerivAt_id' t).const_add (x^2))).mul_const (middle b x-bed x))
    erw [h1.deriv]
    have hn := taper_anti.deriv_nonpos (x := x^2+t)
    linarith [base_pos,mul_nonpos_of_nonpos_of_nonneg hn (lift_pos hb hx).le]
  have he : fibre b x =ᶠ[𝓝 t] fun u => bed x-base*u := by
    have hu : 1/128 < x^2+t := by nlinarith [sq_abs x]
    filter_upwards [(continuousAt_const.add continuousAt_id).preimage_mem_nhds
      (lt_mem_nhds hu)] with r hr
    rw [fibre,taper_zero (show 1/128 ≤ x^2+r from le_of_lt hr),zero_mul,add_zero]
  rw [he.deriv_eq,(((hasDerivAt_id' t).const_mul base).const_sub (bed x)).deriv]
  linarith [base_pos]

theorem fibre_anti (hb : Low b) (x) : StrictAntiOn (fibre b x) (Ici 0) :=
  strictAntiOn_of_deriv_neg (convex_Ici _) (fibre_sm b x).continuous.continuousOn
    fun _ ht => fibre_d hb (interior_subset ht)

theorem blank_le_spine (hb : Low b) (z : ℂ) : blank b z ≤ spine b z.re := by
  simpa [spine,blank] using (fibre_anti hb z.re).antitoneOn
    (left_mem_Ici (a := (0:ℝ))) (show z.im^2 ∈ Ici 0 from sq_nonneg z.im) (sq_nonneg z.im)

theorem blank_peak (b : Fin n → ℝ) (i : Fin (n+1)) :
    blank b =ᶠ[𝓝 (peak i:ℂ)] fun z => 1-base*‖z-(peak i:ℂ)‖^2 := by
  have hs : ‖(peak i:ℂ)‖^2 < 1/256 := by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    nlinarith [peak_small i,sq_abs (peak i),abs_nonneg (peak i)]
  filter_upwards [((continuous_norm.pow 2).continuousAt.preimage_mem_nhds (gt_mem_nhds hs)),
    Complex.continuous_re.continuousAt.eventually (middle_peak b i)] with z hz hm
  rw [blank_near b (le_of_lt hz),hm,cap,norm_xy]
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
  ring

theorem blank_gap (b : Fin n → ℝ) (j : Fin n) :
    blank b =ᶠ[𝓝 (gap j:ℂ)] fun z => b j + base*Sector.quad (z-(gap j:ℂ)) := by
  have hs : ‖(gap j:ℂ)‖^2 < 1/256 := by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    nlinarith [gap_small j,sq_abs (gap j),abs_nonneg (gap j)]
  filter_upwards [((continuous_norm.pow 2).continuousAt.preimage_mem_nhds (gt_mem_nhds hs)),
    Complex.continuous_re.continuousAt.eventually (middle_gap b j)] with z hz hm
  rw [blank_near b (le_of_lt hz),hm,pit,Sector.quad]
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
  ring

end MountainPasses.Ridge
