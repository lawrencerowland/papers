import Paired.SardPacking
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.AffineMap

/-! Uniform polynomial approximation on rescaled squares.
Integrate the two approximating partials along each radius. -/
noncomputable section
open Set Metric
open scoped ContDiff
namespace Paired.Sard

def dx (f : Plane → ℝ) (p : Plane) := fderiv ℝ f p (1,0)
def dy (f : Plane → ℝ) (p : Plane) := fderiv ℝ f p (0,1)
def energy (f : Plane → ℝ) (p : Plane) := (dx f p)^2 + (dy f p)^2

theorem diff_coords (f : Plane → ℝ) (p v : Plane) :
    fderiv ℝ f p v = dx f p * v.1 + dy f p * v.2 := by
  have he : v = v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane) := by
    ext <;> simp
  conv_lhs => rw [he]
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  unfold dx dy
  ring

variable {f : Plane → ℝ}

theorem smooth_dx (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dx f) :=
  (hf.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply contDiff_const

theorem smooth_dy (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dy f) :=
  (hf.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply contDiff_const

theorem smooth_energy (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (energy f) :=
  ((smooth_dx hf).pow 2).add ((smooth_dy hf).pow 2)

theorem frame_norm {z : Plane} (hz : z ∈ frame) : ‖z‖ ≤ 2 := by
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_le,abs_le]
  exact ⟨⟨hz.1.1,hz.2.1⟩,hz.1.2,hz.2.2⟩

theorem action_bound (x : Plane) {L : ℝ} (h : energy f x ≤ 5 * L^2) (hp : 0 < L) :
    ‖fderiv ℝ f x‖ ≤ 6*L := by
  unfold energy at h
  have hi : |dx f x| ≤ 3*L := by nlinarith [sq_abs (dx f x),sq_nonneg (dy f x)]
  have hj : |dy f x| ≤ 3*L := by nlinarith [sq_abs (dy f x),sq_nonneg (dx f x)]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [diff_coords,Real.norm_eq_abs]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith [mul_le_mul hi (le_max_left |v.1| |v.2|) (abs_nonneg v.1)
    (by positivity : 0 ≤ 3*L),mul_le_mul hj (le_max_right |v.1| |v.2|) (abs_nonneg v.2)
    (by positivity : 0 ≤ 3*L)]

def jet (P : ℕ → Plane → ℝ) (n : ℕ) (z : Plane) (t : ℝ) :=
  ∑ i ∈ Finset.range n, P i z * t^i

def link (P Q : ℕ → Plane → ℝ) (a h : ℝ) : ℕ → Plane → ℝ
  | 0, _ => a
  | i+1, z => (h / (i+1:ℝ)) * (P i z * z.1 + Q i z * z.2)

theorem link_degree {P Q : ℕ → Plane → ℝ}
    (hu : ∀ i, Degree i (P i)) (hv : ∀ i, Degree i (Q i)) (a h : ℝ) (i : ℕ) :
    Degree i (link P Q a h i) := by
  cases i with
  | zero => exact Degree.const a
  | succ i => exact (((hu i).mul Degree.fst).add ((hv i).mul Degree.snd)).scale _

theorem link_deriv (P Q : ℕ → Plane → ℝ) (a h : ℝ) (n : ℕ) (z : Plane) (t : ℝ) :
    HasDerivAt (jet (link P Q a h) (n+1) z)
      ((jet P n z t * z.1 + jet Q n z t * z.2)*h) t := by
  have hd (i : ℕ) :
      HasDerivAt (fun s : ℝ => link P Q a h (i+1) z * s^(i+1))
        ((P i z*t^i*z.1 + Q i z*t^i*z.2)*h) t := by
    convert ((hasDerivAt_id' t).pow (i+1)).const_mul (link P Q a h (i+1) z) using 1
    simp only [link,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_one]
    field_simp
  have hh := (HasDerivAt.fun_sum (u := Finset.range n) (fun i _ => hd i)).add_const a
  convert hh using 1
  · funext u
    simp [jet,Finset.sum_range_succ',link]
  simp only [jet,Finset.sum_mul,Finset.sum_add_distrib,add_mul]

def ray (p z : Plane) (h t : ℝ) := p + (t*h) • z

theorem along (hf : ContDiff ℝ ∞ f) (p z : Plane) (h t : ℝ) :
    HasDerivAt (fun u => f (ray p z h u))
      ((dx f (ray p z h t) * z.1 + dy f (ray p z h t) * z.2)*h) t := by
  have hh : HasDerivAt (ray p z h) (h • z) t := by
    simpa only [one_mul] using ((((hasDerivAt_id' t).mul_const h).smul_const z).const_add p)
  have hu := ((hf.differentiable (by simp)) (ray p z h t)).hasFDerivAt.comp_hasDerivAt t hh
  rw [map_smul,smul_eq_mul,diff_coords,mul_comm] at hu
  exact hu

theorem jet_zero (P Q : ℕ → Plane → ℝ) (a h : ℝ) (n : ℕ) (z : Plane) :
    jet (link P Q a h) (n+1) z 0 = a := by
  simp [jet, Finset.sum_range_succ',link]

theorem taylor_jet (n : ℕ) (hf : ContDiff ℝ ∞ f) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p ∈ frame, ∀ h ∈ Ioc (0:ℝ) 1,
      ∃ P : ℕ → Plane → ℝ, (∀ i, Degree i (P i)) ∧
      ∀ z ∈ frame, ∀ t ∈ Icc (0:ℝ) 1, |f (ray p z h t) - jet P n z t| ≤ C * h^n := by
  induction n generalizing f with
  | zero =>
    obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Plane) 4).exists_bound_of_continuousOn
      hf.continuous.continuousOn
    refine ⟨max 1 C,le_max_left ..,fun p hp h hh => ⟨fun _ _ => 0,
      fun _ => Degree.const _,?_⟩⟩
    intro z hz t ht
    have hm : ray p z h t ∈ closedBall (0:Plane) 4 := by
      rw [mem_closedBall,dist_zero_right,ray]
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ht.1 hh.1.le)]
      have hth := mul_le_one₀ ht.2 hh.1.le hh.2
      linarith [frame_norm hp,frame_norm hz,mul_le_of_le_one_left (norm_nonneg z) hth]
    simpa [jet] using (hC _ hm).trans (le_max_right 1 C)
  | succ n ih =>
    obtain ⟨A,hA,hu⟩ := ih (smooth_dx hf)
    obtain ⟨B,hB,hv⟩ := ih (smooth_dy hf)
    let C := 2*A+2*B
    have hC : 1 ≤ C := by unfold C; linarith
    refine ⟨C,hC,?_⟩
    intro p hp h hh
    obtain ⟨P,hP,hu'⟩ := hu p hp h hh
    obtain ⟨Q,hQ,hv'⟩ := hv p hp h hh
    refine ⟨_,link_degree hP hQ (f p) h,?_⟩
    intro z hz t ht
    let R := fun u => f (ray p z h u) - jet (link P Q (f p) h) (n+1) z u
    let D := fun u => (dx f (ray p z h u) * z.1 + dy f (ray p z h u) * z.2)*h -
      (jet P n z u * z.1 + jet Q n z u * z.2)*h
    have hD (u : ℝ) : HasDerivAt R (D u) u :=
      (along hf p z h u).sub (link_deriv P Q (f p) h n z u)
    have hR : R 0 = 0 := by simp only [R,jet_zero,ray,zero_mul,zero_smul,add_zero,sub_self]
    have hh' := hh.1
    have hpw : 0 ≤ C * h^(n+1) := mul_nonneg (by linarith) (by positivity)
    have hd (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : ‖D u‖ ≤ C * h^(n+1) := by
      have he : D u = ((dx f (ray p z h u) - jet P n z u)*z.1 +
          (dy f (ray p z h u) - jet Q n z u)*z.2)*h := by unfold D; ring
      rw [he,Real.norm_eq_abs,abs_mul,abs_of_pos hh',pow_succ,← mul_assoc C]
      apply mul_le_mul_of_nonneg_right _ hh'.le
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      have ha : |z.1| ≤ 2 := abs_le.mpr ⟨hz.1.1,hz.2.1⟩
      have hb : |z.2| ≤ 2 := abs_le.mpr ⟨hz.1.2,hz.2.2⟩
      have h1 := mul_le_mul (hu' z hz u hu) ha (abs_nonneg _) ((abs_nonneg _).trans (hu' z hz u hu))
      have h2 := mul_le_mul (hv' z hz u hu) hb (abs_nonneg _) ((abs_nonneg _).trans (hv' z hz u hu))
      unfold C
      linarith
    have hh'' := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (hD u).hasDerivWithinAt) hd (left_mem_Icc.mpr zero_le_one) ht
    rw [hR,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht.1] at hh''
    exact hh''.trans (mul_le_of_le_one_right hpw ht.2)

theorem jet_degree {P : ℕ → Plane → ℝ} (hP : ∀ i, Degree i (P i)) (n : ℕ) :
    Degree n (fun z => jet P n z 1) := by
  induction n with
  | zero => simpa [jet] using (Degree.const (n := 0) 0)
  | succ n ih =>
    simpa only [jet,Finset.sum_range_succ,one_pow,mul_one] using
      (ih.up (Nat.le_succ n)).add ((hP n).up (Nat.le_succ n))

theorem approximate (n : ℕ) (hf : ContDiff ℝ ∞ f) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p ∈ frame, ∀ h ∈ Ioc (0:ℝ) 1,
      ∃ P, Degree n P ∧ ∀ z ∈ frame, |f (p + h • z) - P z| ≤ C * h^n := by
  obtain ⟨C,hC,hc⟩ := taylor_jet n hf
  refine ⟨C,hC,?_⟩
  intro p hp h hh
  obtain ⟨P,hP,he⟩ := hc p hp h hh
  refine ⟨_,jet_degree hP n,fun z hz => ?_⟩
  simpa [ray] using he z hz 1 (right_mem_Icc.mpr zero_le_one)

end Paired.Sard
