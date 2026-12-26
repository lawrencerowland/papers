import Water.Bend

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Fare
open Paired Paired.Sard

open Last RootRidge FixedFloor
open scoped NNReal

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


open Detour (P Q)
variable {H : ℝ}

/-! Outside the oscillations the cost is bounded uniformly.
The first summit to the pass spends exactly 400 m, and the last
part of the climb follows the moving crest. -/

theorem origin (u : ℝ) : bank u (0,0) = 400 := by
  have h : west 0 = 0 := by simp [west]
  simpa only [h,pass_row] using west_top (setting u 0) le_rfl

theorem descent :
    ∃ C ≥ (0:ℝ), ∀ u, Road (bank u) P (0,0) 400 C := by
  let w := fun t : ℝ => (west t,t)
  have hw : ContDiff ℝ ∞ w := by unfold w west;fun_prop
  obtain ⟨k,hk⟩ := Thread.compact_lip hw (K := Icc (-1:ℝ) 0) isCompact_Icc (convex_Icc _ _)
  refine ⟨k,k.coe_nonneg,fun u => ?_⟩
  have he (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 0) : bank u (w t) = level t :=
    west_top _ ht.2
  have h : Road (bank u) (w 0) (w (-1)) 0 (k*(0-(-1))) := by
    refine climb_back (by norm_num) ?_ k.coe_nonneg hk.dist_le_mul ?_
    · intro t ht
      rw [he _ ht,← square_eq]
      exact ⟨⟨west_in _,by simpa only [w,strip,mem_Icc] using
        (show -2 ≤ t ∧ t ≤ 2 by constructor <;> linarith [ht.1,ht.2])⟩,
        bridge ⟨ht.1,by linarith [ht.2]⟩⟩
    intro x hx y hy h
    simp only [Function.comp_apply,he x hx,he y hy]
    exact down_b.antitoneOn hx hy h
  have h₀ : w 0 = (0,0) := by simp [w,west]
  have h₁ : w (-1) = P := by simp [w,west_mark,P]
  have hl : bank u P = 800 := (RootRidge.valid u).left
  have hr := h.backtrack
  rw [h₀,h₁,hl,origin] at hr
  norm_num at hr
  exact hr

theorem edge_speed {a : ℝ} (ha : 0 < a) :
    ∃ C ≥ (0:ℝ), ∀ u ∈ Icc (98:ℝ) 99, ∀ x ∈ Icc a 1, ∀ y ∈ Icc a 1,
      dist (edge u x) (edge u y) ≤ C * dist x y := by
  let K := Icc (98:ℝ) 99 ×ˢ Icc a 1
  let F := fun p : Plane => edge p.1 p.2
  have hs (p : Plane) (h : p ∈ K) : ContDiffAt ℝ ∞ F p := by
    have hy := ha.trans_le h.2.1
    unfold F edge centre wave RootRidge.phase gain bonus
    fun_prop (disch := first | exact hy.ne' | positivity)
  have hc : ContinuousOn (fderiv ℝ F) K := fun p h =>
    ((hs p h).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  have hv : Convex ℝ K := (convex_Icc _ _).prod (convex_Icc _ _)
  refine ⟨max 0 C,le_max_left ..,fun u hu x hx y hy => ?_⟩
  have ht := hv.norm_image_sub_le_of_norm_fderiv_le
    (fun p hp => (hs p hp).differentiableAt (by simp))
    (fun p hp => (hC _ hp).trans (le_max_right 0 C))
    (show (u,y) ∈ K from ⟨hu,hy⟩) (show (u,x) ∈ K from ⟨hu,hx⟩)
  rw [← dist_eq_norm,← dist_eq_norm,Prod.dist_eq (x := (u,x)),dist_self,
    max_eq_right dist_nonneg] at ht
  exact ht

theorem final_leg (h : ready H) :
    ∃ C ≥ (0:ℝ), ∀ u ∈ Icc (98:ℝ) 99, Road (bank u) (edge u (rowV H)) Q 0 C := by
  obtain ⟨hp,hr⟩ := rowV_small h.1
  obtain ⟨C,hc,hC⟩ := edge_speed hp
  refine ⟨C,hc,fun u hu => ?_⟩
  have he (t : ℝ) (ht : t ∈ Icc (rowV H) 1) : bank u (edge u t) = level t := by
    rw [edge,← RootRidge.row,bank,east_top _ (hp.le.trans ht.1)]
  have h' : edge u 1 = Q := by rw [edge,← RootRidge.row,east_mark]
  rw [← h']
  refine Road.larger (climb (by linarith) ?_ hc (hC _ hu) ?_)
    (mul_le_of_le_one_right hc (by linarith))
  · intro t ht
    rw [he _ ht,← square_eq,edge,← RootRidge.row]
    exact ⟨⟨east_in _ _,⟨by linarith [ht.1],by linarith [ht.2]⟩⟩,
      bridge ⟨by linarith [ht.1],ht.2⟩⟩
  intro x hx y hy h
  simp only [Function.comp_apply,he x hx,he y hy]
  exact up_c.monotoneOn ⟨hp.le.trans hx.1,hx.2⟩ ⟨hp.le.trans hy.1,hy.2⟩ h

end Water.Fare
