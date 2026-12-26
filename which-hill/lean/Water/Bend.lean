import Water.Road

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


/-! Main part of the upper bound. From row V⁻⁶ to row H⁻⁶
follow just (H/v)² of the centre displacement. Each kilometre
in the v parameter has bounded map cost independent of V and u. -/

def remain (u H v : ℝ) := gain u * (1-(H/v)^2)
def midway (u H : ℝ) := traverse u (remain u H)
def edge (u y : ℝ) : Plane := (centre u y,y)
def straightPoint (y : ℝ) : Plane := (0,y)

variable {H V : ℝ}

theorem ratio (h : 0 < H) (hv : H ≤ v) : (H/v)^2 ≤ 1 :=
  (pow_le_pow_left₀ (div_nonneg h.le (h.le.trans hv)) (div_le_one_of_le₀ hv
    (h.le.trans hv)) 2).trans_eq (one_pow _)

theorem residual_deriv (u H : ℝ) (hv : 0 < v) :
    HasDerivAt (remain u H) (gain u * (2*H^2/v^3)) v := by
  convert (((((hasDerivAt_id' v).inv hv.ne').const_mul H).fun_pow 2).const_sub
    (1:ℝ)).const_mul (gain u) using 1
  norm_num
  field_simp

theorem main_margin (u : ℝ) (h : ready H) (hv : H ≤ v) : Margin H v (remain u H) := by
  have hp : 0 < H := by linarith [h.1]
  have he := sub_nonneg.mpr (ratio hp hv)
  have hk := residual_deriv u H (hp.trans_le hv)
  refine ⟨by linarith [h.1],hv,mul_nonneg (gain_bound u).1 he,
    mul_le_of_le_one_left he (gain_bound u).2,hk.differentiableAt,?_⟩
  rw [hk.deriv]
  exact mul_nonneg (gain_bound u).1 (div_nonneg (by positivity) (pow_nonneg (hp.le.trans hv) _))

theorem main_side (u H v : ℝ) :
    side u (remain u H) v = (gain u * H^2/16)*(v⁻¹^2*sin (v^3)) := by
  unfold side remain
  simp only [div_eq_mul_inv,inv_pow]
  ring

theorem main_deriv (u H : ℝ) (hv : 0 < v) :
    HasDerivAt (side u (remain u H)) ((gain u * H^2/16)*
      (3*cos (v^3)-2*(sin (v^3)/v^3))) v := by
  rw [funext (main_side u H)]
  convert ((((hasDerivAt_id' v).inv hv.ne').fun_pow 2).fun_mul
    ((hasDerivAt_id' v).fun_pow 3).sin).const_mul (gain u * H^2/16) using 1
  norm_num
  field_simp
  ring_nf
  simp

theorem main_speed (u : ℝ) (h : ready H)
    (hx : x ∈ Ici H) (hy : y ∈ Ici H) :
    dist (midway u H x) (midway u H y) ≤ H^2*dist x y := by
  have hv (v : ℝ) (hv : v ∈ Ici H) : 4 ≤ v := h.1.trans hv
  have hp (v : ℝ) (hz : v ∈ Ici H) : 0 < v := by linarith [hv v hz]
  rw [Prod.dist_eq]
  apply max_le
  · rw [dist_eq_norm,dist_eq_norm]
    exact (convex_Ici H).norm_image_sub_le_of_norm_deriv_le (f := side u (remain u H))
      (fun v hz => (main_deriv u H (hp v hz)).differentiableAt) (fun v hz => by
        have h₁ : 1 ≤ v^3 := by linarith [(powers (hv v hz)).2.1]
        have h₂ : |sin (v^3)/v^3| ≤ 1 := by
          rw [abs_div,abs_of_pos (by linarith : 0 < v^3)]
          exact div_le_one_of_le₀ ((abs_sin_le_one _).trans h₁) (by linarith)
        have h₃ : |3*cos (v^3)-2*(sin (v^3)/v^3)| ≤ 5 := by
          rw [abs_le] at h₂ ⊢
          constructor <;> linarith [abs_le.mp (abs_cos_le_one (v^3))]
        have h₄ : 0 ≤ gain u * H^2/16 := div_nonneg (mul_nonneg (gain_bound u).1
          (sq_nonneg _)) (by norm_num)
        rw [(main_deriv u H (hp v hz)).deriv,norm_eq_abs,abs_mul,abs_of_nonneg h₄]
        linarith [mul_le_mul_of_nonneg_left h₃ h₄,
          mul_le_of_le_one_left (sq_nonneg H) (gain_bound u).2,sq_nonneg H]) hy hx
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_Ici H).norm_image_sub_le_of_norm_deriv_le (f := rowV)
    (fun v hz => (v_speed (hp v hz)).differentiableAt) (fun v hz => by
      have hh := hp v hz
      rw [(v_speed hh).deriv,norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < v^7)]
      norm_num
      have hk : 1 ≤ v^7 := one_le_pow₀ (by linarith [hv v hz])
      exact (div_le_self (by norm_num) hk).trans (by nlinarith [h.1])) hy hx


theorem bent_leg (hu : 98 ≤ u) (h : ready H) (hv : H ≤ V) (hz : sin (V^3) = 0) :
    Road (bank u) (straightPoint (rowV V)) (edge u (rowV H)) 0 (H^2*(V-H)) := by
  have he : midway u H V = straightPoint (rowV V) := by
    simp [midway,traverse,side,hz,straightPoint]
  have hl : midway u H H = edge u (rowV H) := by
    have hp : 0 < H := by linarith [h.1]
    rw [midway,traverse,edge,swing_near u (rowV_small h.1).2,bonus_off hu,phase_eq hp]
    simp [side,remain,div_self hp.ne']
  rw [← he,← hl]
  apply climb_back hv _ (sq_nonneg H)
    (fun _ hx _ hy => main_speed u h hx.1 hy.1)
    ((fair h hu (fun _ => main_margin u h)).mono Icc_subset_Ici_self)
  intro v hv
  have hm := main_margin u h hv.1
  refine ⟨?_,fair_dry h hu hm⟩
  have hy := rowV_small (h.1.trans hv.1)
  have hx := abs_le.mp (side_bdd u ⟨hm.start,hm.cap⟩)
  rw [← square_eq,midway,traverse]
  exact ⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,⟨by linarith [hy.1],by linarith [hy.2]⟩⟩

theorem meet_zero {N : ℝ} (hn : 4 ≤ N) : ∃ V ∈ Icc N (2*N), sin (V^3) = 0 := by
  let k := ⌈N^3 / (2*π)⌉₊
  have hp : 0 < N := by linarith
  have hl : N^3 ≤ k*(2*π) := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have hh : (k:ℝ) < N^3/(2*π)+1 := Nat.ceil_lt_add_one (by positivity)
  have hu := (lt_div_iff₀ (by positivity : 0 < 2*π)).mp (sub_lt_iff_lt_add.mpr hh)
  have ht : k*(2*π) ≤ (2*N)^3 := by linarith [pi_le_four,(powers hn).2.1]
  obtain ⟨V,hv,he⟩ := intermediate_value_Icc (f := fun z : ℝ => z^3)
    (show N ≤ 2*N by linarith) (by fun_prop)
    (show k*(2*π) ∈ Icc (N^3) ((2*N)^3) from ⟨hl,ht⟩)
  change V^3 = _ at he
  exact ⟨V,hv,by rw [he,← zero_add (k*(2*π)),sin_add_nat_mul_two_pi,sin_zero]⟩

end Water.Fare
