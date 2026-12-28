import Grooves.SpurShape
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

def rho (p : Plane) := √(p.1^2+p.2^2)
def reflect (p : Plane) : Plane := (p.1,-p.2)

@[fun_prop] theorem rho_cont : Continuous rho := by unfold rho;fun_prop

theorem rho_nonneg (p : Plane) : 0 ≤ rho p := Real.sqrt_nonneg _
theorem rho_sq (p : Plane) : rho p ^ 2 = p.1^2+p.2^2 := Real.sq_sqrt (by positivity)
theorem rho_origin : rho 0 = 0 := by norm_num [rho]
theorem rho_x (p : Plane) : |p.1| ≤ rho p := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs];linarith [sq_nonneg p.2]
theorem rho_y (p : Plane) : |p.2| ≤ rho p := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs];linarith [sq_nonneg p.1]

theorem rho_dist (p : Plane) : rho p = euclidean.step p 0 := by
  simp only [rho,Ruler.step,Prod.fst_zero,Prod.snd_zero,sub_zero,euclidean]

theorem rho_lip (p q : Plane) : |rho p-rho q| ≤ euclidean.step p q := by
  rw [rho_dist,rho_dist,abs_le]
  have h := euclidean.step_triangle q p 0
  rw [euclidean.step_comm q p] at h
  constructor <;> linarith [euclidean.step_triangle p q 0]

theorem rho_zero {p : Plane} (h : rho p = 0) : p = 0 :=
  Prod.ext (abs_nonpos_iff.mp ((rho_x p).trans_eq h)) (abs_nonpos_iff.mp ((rho_y p).trans_eq h))

theorem rho_reflect (p : Plane) : rho (reflect p) = rho p := by simp [reflect,rho]

theorem rho_scale (p : Plane) {c : ℝ} (hc : 0 ≤ c) : rho (c • p) = c*rho p := by
  change euclidean.norm (c*p.1) (c*p.2) = c*euclidean.norm p.1 p.2
  exact euclidean.scale _ hc _ _

theorem rho_strict {p q : Plane} (h : p.1^2+p.2^2 < q.1^2+q.2^2) : rho p < rho q :=
  Real.sqrt_lt_sqrt (by positivity) h

/-- One continuously parametrised smooth downhill arc in the central disc. -/
def InsideArc (F : Plane → ℝ) (R : ℝ) (p q : Plane) : Prop :=
  ∃ γ : ℝ → Plane, ContDiff ℝ ∞ γ ∧ γ 0 = p ∧ γ 1 = q ∧
    (∀ t ∈ Icc (0:ℝ) 1, rho (γ t) ≤ R) ∧ AntitoneOn (F ∘ γ) (Icc (0:ℝ) 1)

abbrev InsidePath (F : Plane → ℝ) (R : ℝ) := Relation.ReflTransGen (InsideArc F R)

/-- Local specification of a single summit at the origin. The radius z
    is allowed to warp in the working annulus, with no change at its ends. -/
structure Dome (s : Spec) where
  F : Plane → ℝ
  smooth : ContDiff ℝ ∞ F
  slope : ∀ p q, |F p-F q| ≤ s.L*euclidean.step p q
  top : F 0 = 800
  le : ∀ p, F p ≤ 800
  raised : ∀ p, rho p ≤ s.R → 790 ≤ F p
  peak : ∀ p, rho p ≤ s.R → IsLocalMax F p → p = 0
  outside : ∀ p, 1 ≤ rho p → F p = -s.η
  collar : ∀ p q, s.R ≤ rho p → rho p ≤ rho q → F q ≤ F p
  strict : ∀ p q, s.R ≤ rho p → rho p < rho q → rho p < 1 → F q < F p
  tolerance : ∀ p, |F p-F (reflect p)| ≤ s.δ
  exits : ∀ u : Plane, rho u = s.R → InsidePath F s.R 0 u
  z : Plane → ℝ
  cont : Continuous z
  origin : z 0 = 0
  ext : ∀ p, s.R ≤ rho p → z p = rho p
  inner : ∀ p, rho p < s.R → z p < s.R
  rim_high : ∀ p, rho p = s.R → 800-s.η ≤ F p
  κ : ℝ
  nonneg : 0 ≤ κ
  small : κ*s.R^2 ≤ s.η/2
  n : ℕ
  h : ℝ
  amplitude : s.L*s.R-s.η/2 ≤ 2*n*h
  rim : ℕ → ℝ
  pit : ℕ → ℝ
  first : 0 ≤ rim 0
  last : rim n ∈ Icc (0:ℝ) s.R
  order : ∀ i < n, rim i ≤ pit i ∧ pit i ≤ rim (i+1)
  high : ∀ i ≤ n, ∀ p, z p = rim i → (F p + F (reflect p))/2 = 800-κ*(rim i)^2
  low : ∀ i < n, ∀ p, z p = pit i → (F p + F (reflect p))/2 = 800-κ*(pit i)^2-h

theorem rho_boundary {p : Plane} (h : rho p < 1) :
    ∃ q : Plane, rho q = 1 ∧ euclidean.step p q = 1-rho p := by
  rcases (rho_nonneg p).eq_or_lt with h0|hp
  · have hh := rho_zero h0.symm
    subst p
    refine ⟨(0,1),?_,?_⟩ <;> norm_num [rho,euclidean,Ruler.step]
  let q := (rho p)⁻¹ • p
  have eq : rho q = 1 := by
    rw [rho_scale _ (by positivity : 0 ≤ (rho p)⁻¹),inv_mul_cancel₀ hp.ne']
  refine ⟨q,eq,?_⟩
  have hn : 0 ≤ (rho p)⁻¹ - 1 := sub_nonneg.mpr (one_le_inv₀ hp |>.mpr h.le)
  rw [euclidean.step_comm]
  change euclidean.norm ((rho p)⁻¹*p.1-p.1) ((rho p)⁻¹*p.2-p.2) = _
  rw [show (rho p)⁻¹*p.1-p.1 = ((rho p)⁻¹-1)*p.1 by ring,
    show (rho p)⁻¹*p.2-p.2 = ((rho p)⁻¹-1)*p.2 by ring,euclidean.scale _ hn]
  change ((rho p)⁻¹-1)*rho p = _
  rw [sub_mul,one_mul,inv_mul_cancel₀ hp.ne']

namespace Dome
variable {s : Spec} (D : Dome s) {p q : Plane}

theorem cone (h : rho p < 1) : D.F p ≤ s.L*(1-rho p)-s.η := by
  obtain ⟨q,hq,hd⟩ := rho_boundary h
  have he := (le_abs_self _).trans (D.slope p q)
  rw [D.outside q hq.ge,hd] at he
  linarith

theorem collar_eq (h : s.R ≤ rho p) (he : rho p = rho q) : D.F p = D.F q :=
  le_antisymm (D.collar q p (h.trans_eq he) he.ge) (D.collar p q h he.le)

theorem z_eq (h : D.z p = s.R) : rho p = s.R := by
  have ha : s.R ≤ rho p := le_of_not_gt fun hn => (D.inner _ hn).ne h
  exact (D.ext _ ha).symm.trans h

theorem z_in (h : D.z p ≤ s.R) : rho p ≤ s.R := by
  by_contra! hh
  exact hh.not_ge ((D.ext p hh.le).symm.trans_le h)

theorem rim_le (i : ℕ) (hi : i ≤ D.n) : D.rim i ≤ s.R := by
  have hm : ∀ j ≤ D.n, i ≤ j → D.rim i ≤ D.rim j := by
    intro j hj h
    induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j h ih =>
      exact (ih (by omega)).trans ((D.order j hj).1.trans (D.order j hj).2)
  exact (hm D.n le_rfl hi).trans D.last.2

end Dome

end Sharp
end Grooves
