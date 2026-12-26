import Water.Faint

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


variable {N V C : ℝ}

theorem cheap (hn : 4 ≤ N) (hv : N ≤ V) (ht : 0 < t) (hs : t ≤ seam V) :
    faint t ≤ ticket N := by
  have hp : 0 < N := by linarith
  have hp' := hp.trans_le hv
  rw [faint_exp ht,ticket,exp_le_exp,neg_le_neg_iff]
  have hh : t^2 ≤ rowV N := by
    have he := pow_le_pow_left₀ ht.le hs 2
    rw [seam_sq] at he
    exact he.trans (pow_le_pow_left₀ (by positivity) (inv_anti₀ hp hv) 6)
  unfold rowV at hh
  field_simp at hh ⊢
  linarith

theorem stitch_cont (u : ℝ) : ContinuousOn (stitch u) (Icc 0 1) :=
  (continuousOn_const.mul wiggle_lip.continuousOn).prodMk (continuousOn_id.pow 2)

theorem stitch_bill (hu : 98 ≤ u) (hn : 4 ≤ N) (hv : N ≤ V)
    (hc : ∀ u : ℝ, ∀ t ∈ Icc (0:ℝ) 1, |factorRate (clockBox u t,cos t⁻¹)| ≤ C)
    (hx : x ∈ Icc 0 (seam V)) (hy : y ∈ Icc 0 (seam V)) (h : x ≤ y) :
    bank u (stitch u x) - bank u (stitch u y) ≤ ticket N * C * dist x y := by
  rcases h.eq_or_lt with rfl|h'
  · simp
  have hs := (seam_bound (hn.trans hv)).2.1
  have hi : Icc x y ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hx.1 (hy.2.trans hs)
  have he (t : ℝ) (ht : t ∈ Icc x y) : bank u (stitch u t) = smallHeight u t := by
    apply small_eq hu (hi ht).1
    have ht' := pow_le_pow_left₀ (hi ht).1 (ht.2.trans hy.2) 2
    rw [seam_sq] at ht'
    exact ht'.trans (rowV_small (hn.trans hv)).2
  have hh : ContinuousOn (smallHeight u) (Icc x y) :=
    (((RootRidge.valid u).smooth.continuous.comp_continuousOn (stitch_cont u)).mono hi).congr
      (fun _ ht => (he _ ht).symm)
  obtain ⟨z,hz,he'⟩ := exists_deriv_eq_slope (smallHeight u) h' hh (fun _ ht =>
    (small_rate u (hx.1.trans_lt ht.1)).differentiableAt.differentiableWithinAt)
  have hp := hx.1.trans_lt hz.1
  rw [(small_rate u hp).deriv] at he'
  have ha : |faint z * factorRate (clockBox u z,cos z⁻¹)| ≤ ticket N * C := by
    rw [abs_mul,abs_of_pos (show 0 < faint z by rw [faint_exp hp];positivity)]
    exact mul_le_mul (cheap hn hv hp (hz.2.le.trans hy.2)) (hc _ _ (hi (Ioo_subset_Icc_self hz)))
      (abs_nonneg _) (exp_pos _).le
  rw [he _ (left_mem_Icc.mpr h'.le),he _ (right_mem_Icc.mpr h'.le),
    dist_comm,Real.dist_eq,abs_of_pos (sub_pos.mpr h')]
  rw [he',abs_le] at ha
  linarith only [(le_div_iff₀ (sub_pos.mpr h')).mp ha.1]

theorem short_tail :
    ∃ C ≥ (0:ℝ), ∀ u ≥ (98:ℝ), ∀ N ≥ (4:ℝ), C ≤ N → ∀ V ≥ N, sin (V^3) = 0 →
      ∃ d ≤ ticket N, Road (bank u) (0,0) (straightPoint (rowV V)) d 12 := by
  obtain ⟨C,hc,hC⟩ := speed_compact
  refine ⟨C,hc,fun u hu N hn hk V hv hz => ?_⟩
  obtain ⟨hp,hs,hl⟩ := seam_bound (hn.trans hv)
  have he : 0 < ticket N := exp_pos _
  have hi : uIcc 0 (seam V) ⊆ Icc (0:ℝ) 1 := by
    rw [uIcc_of_le hp.le];exact Icc_subset_Icc_right hs
  have hd : ∀ t ∈ uIcc 0 (seam V), stitch u t ∈ frame ∧ 400 ≤ bank u (stitch u t) := by
    rw [uIcc_of_le hp.le]
    intro t ht
    have h := pow_le_pow_left₀ ht.1 ht.2 2
    rw [seam_sq] at h
    exact stitch_dry hu ht.1 (h.trans (rowV_small (hn.trans hv)).2)
  have hw := leg (stitch u) hd (by norm_num : (0:ℝ) ≤ 12)
    (fun _ hx _ hy => stitch_speed u (hi hx) (hi hy)) (mul_nonneg he.le hc) (by
      rw [uIcc_of_le hp.le]
      exact fun _ hx _ hy h _ => stitch_bill hu hn hv hC hx hy (h hp.le))
  rw [stitch_start,stitch_fits u hz,dist_comm,Real.dist_eq,sub_zero,abs_of_pos hp] at hw
  refine ⟨_,?_,hw.larger (by linarith : 12*seam V ≤ 12)⟩
  rw [mul_assoc]
  apply mul_le_of_le_one_right he.le
  have hv' : 0 < V := by linarith
  exact (mul_le_mul (hk.trans hv) hl hp.le hv'.le).trans_eq (by field_simp)

end Water.Fare
