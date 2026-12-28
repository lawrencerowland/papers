import Grooves.Shape

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Climb
namespace Grooves

variable {x y z t r c : ℝ}

/-- Choose one continuous branch, with the sign given by the first argument. -/
def branch (x t : ℝ) := if x < 0 then -√t else √t

theorem branch_sq (x : ℝ) (ht : 0 ≤ t) : branch x t ^ 2 = t := by
  unfold branch
  split <;> simp [Real.sq_sqrt ht]

theorem branch_self (x : ℝ) : branch x (x^2) = x := by
  rw [branch,Real.sqrt_sq_eq_abs]
  split
  next h => rw [abs_of_neg h,neg_neg]
  next h => exact abs_of_nonneg (le_of_not_gt h)

@[fun_prop] theorem branch_cont (x : ℝ) : Continuous (branch x) := by
  by_cases h : x < 0
  · rw [show (branch x) = fun t => -√t by ext; simp [branch,h]]
    fun_prop
  rw [show (branch x) = fun t => √t by ext; simp [branch,h]]
  fun_prop

def arc (x r c : ℝ) := branch (x^2-1) (r^2-(r*c)^2)
def chart (x r c : ℝ) : Plane := (branch x (1+arc x r c),centre x+r*c)

theorem chart_cont (x : ℝ) : Continuous (fun p : ℝ × ℝ => chart x p.1 p.2) := by
  unfold chart arc
  fun_prop

theorem arc_props (x : ℝ) (hr : r ∈ Ioo (0:ℝ) (1/4)) (hc : |c| ≤ 1) :
    |arc x r c| ≤ r ∧ arc x r c ^ 2 = r^2-(r*c)^2 := by
  have h : |r*c| ≤ r := by
    rw [abs_mul,abs_of_pos hr.1]
    exact mul_le_of_le_one_right hr.1.le hc
  have k : 0 ≤ r^2-(r*c)^2 := by nlinarith [sq_abs (r*c),abs_nonneg (r*c)]
  have e : arc x r c ^ 2 = r^2-(r*c)^2 := branch_sq _ k
  exact ⟨by nlinarith [hr.1,sq_abs (arc x r c),sq_nonneg (r*c)],e⟩

theorem same_centre (hx : 1/2 ≤ |x|) (ht : |t| ≤ 1/4) :
    centre (branch x (1+t)) = centre x := by
  have h : 1/2 ≤ √(1+t) := Real.le_sqrt_of_sq_le (by linarith [(abs_le.mp ht).1])
  unfold branch
  split
  next hy =>
    rw [abs_of_neg hy] at hx
    rw [centre_left (by linarith),centre_left (by linarith)]
  next hy =>
    rw [abs_of_nonneg (le_of_not_gt hy)] at hx
    rw [centre_right h,centre_right hx]

theorem radial (hx : 1/2 ≤ |x|) (hr : r ∈ Ioo (0:ℝ) (1/4)) (hc : |c| ≤ 1) :
    rad (chart x r c).1 (chart x r c).2 = r^2 ∧ off (chart x r c).1 (chart x r c).2 = r*c := by
  obtain ⟨ha,hb⟩ := arc_props x hr hc
  have hd : 0 ≤ 1+arc x r c := by linarith [(abs_le.mp ha).1,hr.2]
  have ho : off (chart x r c).1 (chart x r c).2 = r*c := by
    change centre x + r*c - centre (branch x (1+arc x r c)) = _
    rw [same_centre hx (ha.trans hr.2.le)]
    ring
  refine ⟨?_,ho⟩
  rw [rad,ho]
  change (branch x (1+arc x r c) ^ 2-1)^2+(r*c)^2 = _
  rw [branch_sq x hd,add_sub_cancel_left,hb]
  ring

theorem polar_value (B : Pulse) (hx : 1/2 ≤ |x|) (hr : r ∈ Ioo (0:ℝ) (1/4)) (hc : |c| ≤ 1) :
    hill B (chart x r c) = 800-r^2-B.b (r^2)*(1-c) := by
  obtain ⟨ha,hb⟩ := radial hx hr hc
  have hd : r^2 ≤ 1/16 := by nlinarith [hr.1,hr.2]
  have hv := cap B (ha.le.trans hd)
  rw [loss,ha,hb,Real.sqrt_sq hr.1.le,mul_div_cancel_left₀ _ hr.1.ne'] at hv
  exact hv

theorem chart_back (h : 0 < rad x y) :
    ∃ r c, 0 < r ∧ r^2 = rad x y ∧ |c| ≤ 1 ∧ chart x r c = (x,y) := by
  let r := √(rad x y)
  let c := off x y / r
  have hr : 0 < r := Real.sqrt_pos.mpr h
  have hsq : r^2 = rad x y := Real.sq_sqrt h.le
  have hv : r*c = off x y := mul_div_cancel₀ _ hr.ne'
  have hu : arc x r c = x^2-1 := by
    rw [arc,hv,hsq,rad,add_sub_cancel_right,branch_self]
  refine ⟨r,c,hr,hsq,?_,?_⟩
  · rw [show c = _ from rfl,abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]
    exact off_le _ _
  simp only [chart,hu,hv,off]
  rw [show 1+(x^2-1) = x^2 by ring,branch_self,add_sub_cancel]

/-- A local maximum of a perturbed cap is impossible away from its centre.
The angular variable can improve every cut. At zero loss the derivative
in the radial variable agrees with that of the unperturbed parabola. -/
theorem cap_no_max {B : Pulse} (h : 0 < rad x y) (hq : rad x y < 1/16)
    (hm : IsLocalMax (hill B) (x,y)) : False := by
  obtain ⟨r,c,hr,hsq,hc,e⟩ := chart_back h
  have hr' : r ∈ Ioo (0:ℝ) (1/4) := ⟨hr,by nlinarith⟩
  have hx := (close_to_centre hq.le).1
  rw [← e] at hm
  have ht : IsLocalMax (fun p : ℝ × ℝ => hill B (chart x p.1 p.2)) (r,c) :=
    (show Tendsto (fun p : ℝ × ℝ => chart x p.1 p.2) (𝓝 (r,c)) (𝓝 (chart x r c)) from
      (chart_cont x).continuousAt).eventually hm
  have hz : B.b (r^2)*(1-c) = 0 := by
    by_contra hn
    have h1 : 0 < B.b (r^2) := lt_of_le_of_ne (B.bounds _).1
      (fun k => hn (by rw [← k,zero_mul]))
    have h2 : c < 1 := lt_of_le_of_ne (abs_le.mp hc).2 (fun k => hn (by rw [k,sub_self,mul_zero]))
    have h3 : ∀ᶠ z in 𝓝 c, hill B (chart x r z) ≤ hill B (chart x r c) :=
      (show Tendsto (fun z : ℝ => (r,z)) (𝓝 c) (𝓝 (r,c)) from
        (show Continuous (fun z : ℝ => (r,z)) by fun_prop).continuousAt).eventually ht
    obtain ⟨z,hs,he⟩ := ((show ∀ᶠ z in 𝓝[>] c, z ∈ Ioo c 1 from Ioo_mem_nhdsGT h2).and
      (h3.filter_mono nhdsWithin_le_nhds)).exists
    have h4 : |z| ≤ 1 := abs_le.mpr ⟨(abs_le.mp hc).1.trans hs.1.le,hs.2.le⟩
    rw [polar_value B hx hr' h4,polar_value B hx hr' hc] at he
    nlinarith [hs.1]
  let k (s : ℝ) := B.b (s^2)*(1-c)
  have hk : IsLocalMin k r := by
    exact Filter.Eventually.of_forall fun s => show B.b (r^2)*(1-c) ≤ B.b (s^2)*(1-c) by
      rw [hz]; exact mul_nonneg (B.bounds _).1 (sub_nonneg.mpr (abs_le.mp hc).2)
  have hh : IsLocalMax (fun s : ℝ => 800-s^2-k s) r := by
    have h3 : ∀ᶠ s in 𝓝 r, hill B (chart x s c) ≤ hill B (chart x r c) :=
      (show Tendsto (fun s : ℝ => (s,c)) (𝓝 r) (𝓝 (r,c)) from
        (show Continuous (fun s : ℝ => (s,c)) by fun_prop).continuousAt).eventually ht
    filter_upwards [h3,isOpen_Ioo.mem_nhds hr'] with s he hs
    rw [polar_value B hx hs hc,polar_value B hx hr' hc] at he
    exact he
  have kd : DifferentiableAt ℝ k r := by
    have hd := B.smooth.differentiable (by simp)
    unfold k
    fun_prop
  have hmin := hk.hasDerivAt_eq_zero kd.hasDerivAt
  have hmax := hh.hasDerivAt_eq_zero
    (((hasDerivAt_const r (800:ℝ)).sub ((hasDerivAt_id' r).pow 2)).sub kd.hasDerivAt)
  norm_num at hmax
  linarith

end Grooves
