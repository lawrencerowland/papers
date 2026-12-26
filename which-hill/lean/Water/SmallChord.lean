import Water.SoftWave

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}

/-! A lower bound for the range swept out by the slow settings
between 97 and 98, measured on the second of the two cuts. -/

def edgeAngle (k : ℝ) := √(k+spacing) - √k

theorem angle_control (hk : 129 < k) :
    0 < sin (edgeAngle k) ∧ sin (edgeAngle k) ≤ 1/√k ∧
    1/(1000*k) < sin (edgeAngle k) / √(k+spacing) := by
  have hs := spacing_ok
  have hp : 0 < k := by linarith
  have hq : 0 < k+spacing := by linarith [hs.1]
  have hx : 1 < √k := (lt_sqrt (by norm_num : (0:ℝ) ≤ 1)).mpr (by linarith)
  have hy : √k < √(k+spacing) := sqrt_lt_sqrt hp.le (by linarith [hs.1])
  have hd : 0 < edgeAngle k := sub_pos.mpr hy
  have he : edgeAngle k * (√(k+spacing)+√k) = spacing := by
    rw [edgeAngle,mul_comm,← sq_sub_sq,sq_sqrt hq.le,sq_sqrt hp.le]
    ring
  have hb : edgeAngle k ≤ 1/√k := by
    rw [le_div_iff₀ (by positivity : 0 < √k)]
    nlinarith [hs.2]
  have hl : edgeAngle k/2 ≤ sin (edgeAngle k) :=
    half_sine ⟨hd,hb.trans (div_le_self (by norm_num) hx.le)⟩
  refine ⟨by linarith,(sin_le hd.le).trans hb,?_⟩
  have h₁ : 1/100 < spacing := by unfold spacing;linarith [pi_gt_three]
  have h₂ : spacing ≤ 4*sin (edgeAngle k)*√(k+spacing) := by
    nlinarith [mul_le_mul_of_nonneg_right hl (sqrt_nonneg (k+spacing))]
  rw [div_lt_div_iff₀ (by positivity : 0 < 1000*k) (by positivity : 0 < √(k+spacing))]
  apply lt_of_mul_lt_mul_right _ (sqrt_nonneg (k+spacing))
  have he' := mul_lt_mul_of_pos_right (h₁.trans_le h₂) hp
  nlinarith only [he',sq_sqrt hq.le,hk,hs.2]

theorem pick_both :
    ∃ M ≥ (129:ℝ), ∀ k > M, ∃ v ∈ Ioo (99:ℝ) 99.2, (∃ m : ℤ, k*v = √k+m*(2*π)) ∧
    ∃ u ∈ Ioo (97:ℝ) 98, (1+RootRidge.bonus u*(√(k+spacing))⁻¹)*sin (edgeAngle k)
      = wave spacing v := by
  obtain ⟨c,hc,hh⟩ := pick_angle
  refine ⟨max 129 ((2/c)^2),le_max_left ..,fun k hk => ?_⟩
  obtain ⟨hp,he⟩ := max_lt_iff.mp hk
  have hp' : 0 < k := by linarith
  have ht := (lt_sqrt (by positivity : 0 ≤ 2/c)).mpr he
  have h₀ : 2/√k < c := (div_lt_iff₀ (by positivity)).mpr (by
    linarith [(div_lt_iff₀ hc).mp ht])
  obtain ⟨ha,hb,hd⟩ := angle_control hp
  have hw : 1/(10000*k) ≤ 1/√k := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [sq_sqrt hp'.le]
  obtain ⟨v,hv,hm,hl,hu⟩ := hh k hp _ ha (by
    linarith [show 2/√k = 1/√k+1/√k by ring])
  let g := fun u => (1+RootRidge.bonus u*(√(k+spacing))⁻¹)*sin (edgeAngle k)
  have h₁ : g 98 < wave spacing v := by
    unfold g RootRidge.bonus
    rw [smoothTransition.zero_of_nonpos (by norm_num : (98:ℝ)-98 ≤ 0)]
    simpa using hl
  have h₂ : wave spacing v < g 97 := by
    unfold g RootRidge.bonus
    rw [smoothTransition.one_of_one_le (by norm_num : (1:ℝ) ≤ 98-97)]
    rw [div_eq_mul_inv (sin (edgeAngle k))] at hd
    linarith
  have hc' : Continuous g := by unfold g RootRidge.bonus;fun_prop
  obtain ⟨u,hs,hi⟩ := intermediate_value_Icc' (by norm_num : (97:ℝ) ≤ 98) hc'.continuousOn
    (show wave spacing v ∈ Icc (g 98) (g 97) from ⟨h₁.le,h₂.le⟩)
  refine ⟨v,hv,hm,u,⟨hs.1.lt_of_ne ?_,hs.2.lt_of_ne ?_⟩,hi⟩
  · rintro rfl
    exact h₂.ne hi.symm
  · rintro rfl
    exact h₁.ne hi

end Water.Track
