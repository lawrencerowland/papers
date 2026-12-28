import Grooves.Reading
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

/-- The strict fall towards the outer edge and the joining slope
    use only the unused part of the gradient budget. -/
structure Summit (s : Spec) where
  G : Grid s
  κ : ℝ
  kp : 0 < κ
  small : κ*s.R^2 ≤ s.η/2
  spare : ∀ p q, rho p ≤ s.R → rho q ≤ s.R →
    |κ*G.gauge p^2-κ*G.gauge q^2| ≤ (s.L-G.rate)*euclidean.step p q
  α : ℝ
  ap : 0 < α
  asmall : α ≤ 1
  steep : (800+s.η)*(1+α) ≤ s.L*(1-s.R)

theorem box_of_rho {s : Spec} {p : Plane} (h : rho p ≤ s.R) : p ∈ unitBox :=
  ⟨abs_le.mp ((rho_x p).trans (h.trans s.Rs.le)),
    abs_le.mp ((rho_y p).trans (h.trans s.Rs.le))⟩

namespace Summit

theorem exists_summit (s : Spec) : Nonempty (Summit s) := by
  obtain ⟨G⟩ := Grid.exists_grid s
  have hf : ContDiff ℝ ∞ (fun p => G.gauge p^2) := by fun_prop
  obtain ⟨B,hB,hlip⟩ := smooth_bound (fun u _hu => hf.contDiffAt (x:=u))
  have h₁ : Continuous (fun k : ℝ => k*s.R^2) := by fun_prop
  have h₂ : Continuous (fun k : ℝ => k*B) := by fun_prop
  have h₃ : Continuous (fun a : ℝ => (800+s.η)*(1+a)) := by fun_prop
  have h0 : (800+s.η)*(1+0) < s.L*(1-s.R) := by linarith [s.length_R,s.hp]
  obtain ⟨a,ha,ha',hc⟩ := pick_above zero_lt_one (h₃.continuousAt.eventually (gt_mem_nhds h0))
  obtain ⟨k,hk,_,hs,hr⟩ := pick_above zero_lt_one
    ((h₁.continuousAt.eventually (gt_mem_nhds
      (show 0*s.R^2 < s.η/2 by linarith [s.hp]))).and
    (h₂.continuousAt.eventually (gt_mem_nhds
      (show 0*B < s.L-G.rate by linarith [show G.rate < s.L from G.margin]))))
  refine ⟨⟨G,k,hk,hs.le,?_,a,ha,ha'.le,hc.le⟩⟩
  intro p q hp hq
  have h := hlip p (box_of_rho hp) q (box_of_rho hq)
  have hd : dist p q ≤ euclidean.step p q := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact max_le (euclidean.horiz _ _) (euclidean.vert _ _)
  rw [← mul_sub,abs_mul,abs_of_pos hk]
  refine (mul_le_mul_of_nonneg_left h hk.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul hr.le hd dist_nonneg ((mul_nonneg hk.le hB).trans hr.le)

variable {s : Spec} (S : Summit s) {i : ℕ} {x y r t : ℝ} {p q u v : Plane}

def base (x : ℝ) := 800-S.κ*x^2
def fall := S.base s.R+s.η
def outsideStep (p : Plane) := rise S.α ((rho p-s.R)/(1-s.R))
def height (p : Plane) := S.base (S.G.gauge p)-S.G.depth p-S.fall*S.outsideStep p

theorem base_anti (hx : 0 ≤ x) (h : x < y) : S.base y < S.base x := by
  unfold base
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left (by nlinarith : x^2 < y^2) S.kp) _

theorem base_le (x : ℝ) : S.base x ≤ 800 :=
  sub_le_self _ (mul_nonneg S.kp.le (sq_nonneg _))

theorem base_ge (hx : x ∈ Icc 0 s.R) : 800-s.η/2 ≤ S.base x := by
  unfold base
  have h := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 2) S.kp.le).trans S.small
  linarith

theorem fall_pos : 0 < S.fall := by
  unfold fall
  linarith [s.hp,S.base_ge (right_mem_Icc.mpr s.Rp.le)]

theorem fall_bound : S.fall*(1+S.α) ≤ s.L*(1-s.R) :=
  (mul_le_mul_of_nonneg_right (add_le_add_right (S.base_le s.R) s.η) (show 0 ≤ 1+S.α by linarith [S.ap])).trans S.steep

end Summit

end Sharp
end Grooves
