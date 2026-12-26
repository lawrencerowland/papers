import Water.Fan

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Movie
open Paired Paired.Sard

open Last SixCases LocalView Metric

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


abbrev dt := ContinuousLinearMap.fst ℝ ℝ Plane
abbrev dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane)
abbrev dy := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane)

def clock (w : Lifted) : Lifted :=
  ((((-w.1.1.1.2,w.1.1.1.1),-w.1.1.2*w.1.2.1),(w.1.2.1^2,0)),0)
def across (w : Lifted) : Lifted := ((((0,0),w.1.2.1),(0,0)),w.1.2.1^2)
def along (w : Lifted) : Lifted := ((((0,0),0),(0,w.1.2.1^2)),0)

def velocity (w : Lifted) : Domain →L[ℝ] Lifted :=
  dt.smulRight (clock w)+dx.smulRight (across w)+dy.smulRight (along w)

theorem velocity_smooth : ContDiff ℝ ∞ velocity := by
  unfold velocity clock across along
  apply ContDiff.add
  · apply ContDiff.add <;> apply ContDiff.smulRight <;> fun_prop
  apply ContDiff.smulRight <;> fun_prop

variable {p : Domain}

theorem point_rate (hp : p.1 ≠ 0) :
    HasFDerivAt point (p.1⁻¹^2 • velocity (point p)) p := by
  have ht : HasFDerivAt Prod.fst dt p := hasFDerivAt_fst
  have hx : HasFDerivAt (fun p : Domain => p.2.1) dx p :=
    hasFDerivAt_fst.comp p hasFDerivAt_snd
  have hy : HasFDerivAt (fun p : Domain => p.2.2) dy p :=
    hasFDerivAt_snd.comp p hasFDerivAt_snd
  have hr := (hasDerivAt_inv hp).comp_hasFDerivAt p ht
  have hf := hx.mul hr
  change HasFDerivAt (fun z => point z) _ p
  simp only [point,div_eq_mul_inv]
  convert (((hr.sin.prodMk hr.cos).prodMk hf).prodMk (ht.prodMk hy)).prodMk hx using 1
  apply ContinuousLinearMap.ext; intro v
  ext <;> simp [velocity,clock,across,along,dt,dx,dy] <;> field_simp

theorem inv_rate (k : ℕ) (hp : p.1 ≠ 0) :
    HasFDerivAt (fun p : Domain => p.1⁻¹^k)
      ((p.1⁻¹^(k+2) * (-(k:ℝ)*p.1)) • dt) p := by
  have ht : HasFDerivAt Prod.fst dt p := hasFDerivAt_fst
  convert ((hasDerivAt_inv hp).pow k).comp_hasFDerivAt p ht using 1
  apply ContinuousLinearMap.ext; intro v
  simp [dt]
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.add_one_sub_one,Nat.cast_add,Nat.cast_one,pow_add,pow_one]
    field_simp
    simp

end Water.Movie
