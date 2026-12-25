import MountainPasses.Ridge.Model.BlankCritical

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal ComplexConjugate
namespace MountainPasses.Ridge

variable {n : ℕ} {i : Fin (n+1)} {j : Fin n} {k l : ℕ} {x y : ℝ} {z : ℂ}
variable {b : Fin n → ℝ}

/-- Disjoint enlarged discs leave an open collar for gluing. -/
structure Room (b : Fin n → ℝ) (r : ℝ) : Prop where
  pos : 0 < r
  small : 6*r < dx n
  localForm : ∀ j : Fin n, ∀ z ∈ ball (gap j:ℂ) (3*r),
    blank b z = b j + base*Sector.quad (z-(gap j:ℂ))

theorem rooms (b : Fin n → ℝ) : ∃ r, Room b r := by
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j : Fin n, ∀ z ∈ ball (gap j:ℂ) (3*r),
      blank b z = b j + base*Sector.quad (z-(gap j:ℂ)) := by
    rw [eventually_all]
    intro j
    obtain ⟨d,hd,hh⟩ := Metric.mem_nhds_iff.mp (blank_gap b j)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith : 0 < d/3))] with r hr
    exact fun _ hz => hh (ball_subset_ball (by linarith [show r < d/3 from hr] : 3*r ≤ d) hz)
  have ht : ∀ᶠ r in 𝓝[>] (0:ℝ), Room b r := by
    filter_upwards [he,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by linarith [dx_pos n] : 0 < dx n/6))] with r hr hp hu
    exact ⟨hp,by linarith [show r < dx n/6 from hu],hr⟩
  exact ht.exists

def sew {n : ℕ} (T : Fin n → ℂ ≃ₜ ℂ) (z : ℂ) := z + ∑ j, (T j z-z)

theorem sew_cont (T : Fin n → ℂ ≃ₜ ℂ) : Continuous (sew T) :=
  continuous_id.add (continuous_finset_sum _ fun j _ => (T j).continuous.sub continuous_id)

variable {r : ℝ}

/-- Each individual homeomorphism fixes the complement of its small disc. -/
structure Patches (r : ℝ) (T : Fin n → ℂ ≃ₜ ℂ) : Prop where
  small : 6*r < dx n
  exterior : ∀ j z, 2*r ≤ dist z (gap j:ℂ) → T j z = z

namespace Patches
variable {T : Fin n → ℂ ≃ₜ ℂ} (h : Patches r T)
include h

theorem symm : Patches r (fun j => (T j).symm) := by
  refine ⟨h.small,fun j z hz => (T j).injective ?_⟩
  rw [Homeomorph.apply_symm_apply,h.exterior j z hz]

theorem interior (j : Fin n) (hz : z ∈ ball (gap j:ℂ) (3*r)) :
    T j z ∈ ball (gap j:ℂ) (3*r) := by
  by_contra he
  have hh := h.symm.exterior j _ (show 2*r ≤ dist (T j z) (gap j:ℂ) by
    rw [mem_ball] at hz he
    linarith [dist_nonneg (x := z) (y := (gap j:ℂ))])
  rw [Homeomorph.symm_apply_apply] at hh
  exact he (hh ▸ hz)

theorem same (j : Fin n) (hz : z ∈ ball (gap j:ℂ) (3*r)) : sew T z = T j z := by
  rw [sew,Finset.sum_eq_single j,add_sub_cancel]
  · intro k _ hkj
    have he : 2*r ≤ dist z (gap k:ℂ) := by
      have ht := dist_triangle (gap k:ℂ) z (gap j:ℂ)
      rw [dist_comm _ z] at ht
      linarith [h.small,gap_dist k j hkj,mem_ball.mp hz,dist_nonneg (x := z) (y := (gap j:ℂ))]
    rw [h.exterior k z he,sub_self]
  simp

theorem away (hz : ∀ j : Fin n, 2*r ≤ dist z (gap j:ℂ)) : sew T z = z := by
  rw [sew,Finset.sum_eq_zero (fun j _ => sub_eq_zero.mpr (h.exterior j _ (hz j))),add_zero]

theorem left (z) : sew (fun j => (T j).symm) (sew T z) = z := by
  by_cases he : ∃ j : Fin n, z ∈ ball (gap j:ℂ) (3*r)
  · obtain ⟨j,hz⟩ := he
    rw [h.same j hz,h.symm.same j (h.interior j hz),Homeomorph.symm_apply_apply]
  have hh (j : Fin n) : 2*r ≤ dist z (gap j:ℂ) := by
    have hn : ¬dist z (gap j:ℂ) < 3*r := fun hu => he ⟨j,hu⟩
    linarith [dist_nonneg (x := z) (y := (gap j:ℂ))]
  rw [h.away hh,h.symm.away hh]

def glue (h : Patches r T) : ℂ ≃ₜ ℂ where
  toFun := sew T
  invFun := sew fun j => (T j).symm
  left_inv := h.left
  right_inv := h.symm.left
  continuous_toFun := sew_cont _
  continuous_invFun := sew_cont _

end Patches

theorem dx_le (n) : dx n ≤ 1/64 := by
  rw [dx]
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem real_distance (z : ℂ) (x : ℝ) : |z.re-x| ≤ dist z (x:ℂ) := by
  simpa only [Complex.sub_re,Complex.ofReal_re,dist_eq_norm] using Complex.abs_re_le_norm (z-(x:ℂ))

theorem near_small (h : Room b r) (hz : z ∈ ball (gap j:ℂ) (3*r)) : ‖z‖ < 1/16 := by
  have ht := norm_le_norm_sub_add z (gap j:ℂ)
  rw [← dist_eq_norm,Complex.norm_real,Real.norm_eq_abs] at ht
  linarith [mem_ball.mp hz,gap_small j,h.small,dx_le n,h.pos]

end MountainPasses.Ridge
