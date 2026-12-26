import Water.Rate

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient
namespace Water
open MountainPasses

namespace Probe
/-! Response of the product saddle to a three-level area measurement. -/

def delta (F : ℝ → ℝ) (x h : ℝ) := F (x+h) - 2*F x + F (x-h)
def logTerm (x : ℝ) := x * Real.log x
def cusp (x : ℝ) := - logTerm x
def psi (x : ℝ) := delta logTerm x 1

variable {x y z h : ℝ}

@[simp] theorem cusp_zero : cusp 0 = 0 := by simp [cusp,logTerm]
@[simp] theorem cusp_neg (x : ℝ) : cusp (-x) = -cusp x := by
  simp [cusp,logTerm,Real.log_neg_eq_log]

theorem delta_odd (x h : ℝ) : delta cusp (-x) h = -delta cusp x h := by
  unfold delta
  rw [show -x+h = -(x-h) by ring,show -x-h = -(x+h) by ring,
    cusp_neg,cusp_neg,cusp_neg]
  ring

@[simp] theorem delta_zero (h : ℝ) : delta cusp 0 h = 0 := by simp [delta]

theorem scale (x : ℝ) (hh : 0 < h) :
    logTerm (x*h) = h*logTerm x + x*h*Real.log h := by
  by_cases hx : x = 0
  · simp [hx,logTerm]
  unfold logTerm
  rw [Real.log_mul hx hh.ne']
  ring

theorem right_shape (x : ℝ) (hh : 0 < h) : delta cusp (x*h) h = -h*psi x := by
  unfold delta cusp psi
  rw [show x*h+h = (x+1)*h by ring,show x*h-h = (x-1)*h by ring,
    scale _ hh,scale _ hh,scale _ hh]
  unfold delta
  ring

theorem left_shape (x : ℝ) (hh : 0 < h) : delta cusp (-(x*h)) h = h*psi x := by
  rw [delta_odd,right_shape _ hh]
  ring

theorem logTerm_deriv (hx : 0 < x) :
    HasDerivAt logTerm (Real.log x + 1) x := by
  have he := (hasDerivAt_id' x).mul (Real.hasDerivAt_log hx.ne')
  simpa only [one_mul,mul_inv_cancel₀ hx.ne'] using he

theorem psi_deriv (hx : 1 < x) :
    HasDerivAt psi (Real.log (1-1/x^2)) x := by
  have hu : 0 < x-1 := by linarith
  have hv : 0 < x+1 := by linarith
  have hw : 0 < x := by linarith
  have h1 := (logTerm_deriv hv).comp x ((hasDerivAt_id' x).add_const 1)
  have h2 := (logTerm_deriv hw).const_mul 2
  have h3 := (logTerm_deriv hu).comp x ((hasDerivAt_id' x).sub_const 1)
  have he := (h1.sub h2).add h3
  rw [show 1-1/x^2 = ((x+1)*(x-1))/x^2 by field_simp; ring,
    Real.log_div (mul_pos hv hu).ne' (by positivity),Real.log_mul hv.ne' hu.ne',
    Real.log_pow]
  convert he using 1
  norm_num
  ring

theorem psi_slope (hx : x ∈ Icc (2:ℝ) 4) : deriv psi x ≤ -(1/16) := by
  have hx1 : 1 < x := by linarith [hx.1]
  have hsq : 1 < x^2 := by nlinarith
  have hp : 0 < 1-1/x^2 := sub_pos.mpr ((div_lt_one (by linarith : 0 < x^2)).mpr hsq)
  rw [(psi_deriv hx1).deriv]
  apply (Real.log_le_sub_one_of_pos hp).trans
  linarith [one_div_le_one_div_of_le (by linarith : 0 < x^2)
    (show x^2 ≤ 16 by nlinarith [hx.1,hx.2])]

theorem psi_drop (hx : x ∈ Icc (2:ℝ) 4) (hy : y ∈ Icc (2:ℝ) 4) (hxy : x ≤ y) :
    (y-x)/16 ≤ psi x - psi y := by
  let f := fun z => psi z + z/16
  have hd (t : ℝ) (ht : t ∈ Icc (2:ℝ) 4) :
      HasDerivAt f (deriv psi t + 1/16) t :=
    (psi_deriv (show 1 < t by linarith [ht.1])).differentiableAt.hasDerivAt.add
      ((hasDerivAt_id' t).div_const 16)
  have hm : AntitoneOn f (Icc (2:ℝ) 4) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    linarith [psi_slope (interior_subset ht)]
  have he := hm hx hy hxy
  unfold f at he
  linarith

theorem psi_four : 0 < psi 4 := by
  have hp := Real.log_pos (by norm_num :
    (1:ℝ) < ((5:ℝ)^5 * 3^3) / 4^8)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow,Real.log_pow,Real.log_pow] at hp
  norm_num [psi,delta,logTerm] at hp ⊢
  linarith

theorem psi_pos (hx : x ∈ Icc (2:ℝ) 4) : 0 < psi x := by
  have hl := psi_drop hx (right_mem_Icc.mpr (by norm_num)) hx.2
  linarith [psi_four,hx.2]

/-- Compare a contrast centred at a pass with one displaced by x. -/
theorem signal (hx : 0 < x) (hxh : x < h) :
    2*x*Real.log (h/x) ≤ delta cusp (-x) h := by
  have hh := hx.trans hxh
  have hp := Real.log_nonneg (show 1 ≤ (h+x)/h from
    (one_le_div hh).mpr (by linarith))
  have hn := Real.log_neg (div_pos (sub_pos.mpr hxh) hh)
    ((div_lt_one hh).mpr (by linarith))
  rw [Real.log_div (by positivity) hh.ne'] at hp
  rw [Real.log_div (sub_pos.mpr hxh).ne' hh.ne'] at hn
  rw [Real.log_div hh.ne' hx.ne',delta,show -x+h = h-x by ring,
    show -x-h = -(h+x) by ring,cusp_neg,cusp_neg]
  unfold cusp logTerm
  linarith [mul_nonneg (add_nonneg hh.le hx.le) hp,
    mul_neg_of_pos_of_neg (sub_pos.mpr hxh) hn]

theorem delta_error {F G : ℝ → ℝ} {e : ℝ}
    (ha : |F (x-h)-G (x-h)| ≤ e) (hb : |F x-G x| ≤ e)
    (hc : |F (x+h)-G (x+h)| ≤ e) :
    |delta F x h - delta G x h| ≤ 4*e := by
  unfold delta
  rw [abs_le] at *
  constructor <;> linarith [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2]

end Probe
end Water
