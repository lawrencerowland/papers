import Water.WindFlat

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Last
open Paired Paired.Sard

local notation "S" => Real.smoothTransition

/-! Heights in metres on the same four by four square. u is a real
parameter. A row carries a translated narrow ridge on its right arm. -/

def foot (y : ℝ) := 400+400*S (-y)-800*S (-y-1)-400*S (y/2)
def extra (y : ℝ) := 400*S (y/2)+300*S (4*y)+100*S y-800*S (y-1)
def level (y : ℝ) := foot y + extra y
def west (y : ℝ) := -S (-2*y)
def east (u y : ℝ) := S (2*y-1)+(1-S (128*y-1))*sin (u*y⁻¹)/8
def bump (x : ℝ) := S (1-256*x^2)
def factor (x y : ℝ) := 1-S (-y)*(x-west y)^2/80
def raw (u : ℝ) (p : Plane) :=
  taper p.1 * (foot p.2 * factor p.1 p.2 + extra p.2 * bump (p.1-east u p.2))

variable {u v x y z : ℝ}

theorem smoothed :
    ContDiff ℝ ∞ (fun p : Space => extra p.2 * bump (p.1.2-east p.1.1 p.2)) := by
  let f : Z → ℝ := fun z =>
    bump (z.1.1.2-(S (2*z.1.2-1)+(1-S (128*z.1.2-1))*z.2.1/8))
  have hf : ContDiff ℝ ∞ f := by unfold f bump;fun_prop
  let g := fun p : Space => bump (p.1.2-east p.1.1 p.2)
  have hg (b : ℝ) (hb : 0 < b) : ContDiff ℝ ∞ (fun p : Space => S (b*p.2)*g p) := by
    simpa only [f,g,east,xyz,phase,one_mul] using oscillate hf b hb
  have hh : ContDiff ℝ ∞ (fun p : Space => S (p.2/2)*g p) := by
    convert hg (1/2) (by norm_num) using 1
    ext p;rw [one_div,inv_mul_eq_div]
  have hi : ContDiff ℝ ∞ (fun p : Space => S p.2*g p) := by
    simpa only [one_mul] using hg 1 zero_lt_one
  have hj : ContDiff ℝ ∞ (fun p : Space => S (p.2-1)*g p) := by
    have h := (show ContDiff ℝ ∞ (fun p : Space => S (p.2-1)) by fun_prop).mul hi
    convert h using 1
    ext p
    rcases le_total p.2 1 with he|he
    · rw [smoothTransition.zero_of_nonpos (sub_nonpos.mpr he),zero_mul,zero_mul]
    rw [smoothTransition.one_of_one_le he,one_mul]
  change ContDiff ℝ ∞ (fun p : Space => extra p.2*g p)
  convert (((contDiff_const (c := (400:ℝ))).mul hh).add
    ((contDiff_const (c := (300:ℝ))).mul (hg 4 (by norm_num))) |>.add
    ((contDiff_const (c := (100:ℝ))).mul hi) |>.sub
    ((contDiff_const (c := (800:ℝ))).mul hj)) using 1
  ext p;unfold extra;ring

theorem joint : ContDiff ℝ ∞ (fun p : ℝ × Plane => raw p.1 p.2) := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × Plane => ((p.1,p.2.1),p.2.2)) := by fun_prop
  have he := smoothed.comp h
  unfold raw
  apply ContDiff.mul
  · unfold taper;fun_prop
  apply ContDiff.add
  · apply ContDiff.mul
    · unfold foot;fun_prop
    unfold factor west;fun_prop
  exact he

theorem smooth (u : ℝ) : ContDiff ℝ ∞ (raw u) :=
  by
    have hf := joint.comp (show ContDiff ℝ ∞ (fun p : Plane => (u,p)) by fun_prop)
    exact hf

end Water.Last
