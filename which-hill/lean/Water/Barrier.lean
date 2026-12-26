import Water.Join

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Last
open Paired Paired.Sard

local notation "S" => Real.smoothTransition

variable {u v x y z : ℝ}

/-! Every proposed crossing has a last visit to the middle row. Its
horizontal coordinate cannot approach both sides of a fixed gap. -/

theorem trap (hy : y ∈ Ioc (0:ℝ) 2) (hh : 400 ≤ raw u (x,y)) :
    |x-east u y| < 1/16 := by
  apply bump_in
  intro he
  rw [right_side _ _ hy.1.le,he,mul_zero,add_zero] at hh
  have hv := down_base (by norm_num : (0:ℝ) ∈ _) ⟨hy.1.le,hy.2⟩ hy.1
  rw [base_mid] at hv
  have hs : y ∈ strip := ⟨by linarith [hy.1],hy.2⟩
  exact hv.not_ge (hh.trans (mul_le_of_le_one_left (foot_nonneg hs) (smoothTransition.le_one _)))

theorem find_turn (hu : 0 < u) (hy : 0 < y) {a : ℝ} (ha : 0 < a) :
    ∃ r ∈ Ioc (0:ℝ) y, east u r = sin a/8 := by
  let δ := min y (1/128)
  have hd : 0 < δ := lt_min hy (by norm_num)
  have hp := Real.pi_pos
  obtain ⟨n,hn⟩ := exists_nat_gt (u/δ/(2*π))
  have hr : u/δ < a + n*(2*π) := by
    linarith [(div_lt_iff₀ (by positivity : 0 < 2*π)).mp hn]
  let r := u / (a+n*(2*π))
  have hden : 0 < a+n*(2*π) := by positivity
  have he : r ≤ δ := (div_le_iff₀ hden).mpr (by linarith [(div_lt_iff₀ hd).mp hr])
  have hs := he.trans (min_le_right y (1/128))
  refine ⟨r,⟨div_pos hu hden,he.trans (min_le_left _ _)⟩,?_⟩
  rw [east,smoothTransition.zero_of_nonpos (by linarith : 2*r-1 ≤ 0),
    smoothTransition.zero_of_nonpos (by linarith : 128*r-1 ≤ 0),
    show u*r⁻¹ = a+n*(2*π) by unfold r;field_simp,
    Real.sin_add_nat_mul_two_pi,sub_zero,one_mul,zero_add]

theorem two_sides (hu : u ≠ 0) (hy : 0 < y) :
    (∃ r ∈ Ioc (0:ℝ) y, east u r = 1/8) ∧
    (∃ r ∈ Ioc (0:ℝ) y, east u r = -(1/8)) := by
  obtain ⟨a,ha,he⟩ := find_turn (abs_pos.mpr hu) (lt_min hy (by norm_num : (0:ℝ)<1/128))
    (by positivity : 0 < π/2)
  obtain ⟨b,hb,hf⟩ := find_turn (abs_pos.mpr hu) (lt_min hy (by norm_num : (0:ℝ)<1/128))
    (by positivity : 0 < π/2+π)
  rw [Real.sin_pi_div_two] at he
  rw [Real.sin_add_pi,Real.sin_pi_div_two,neg_div] at hf
  have ha' : a ∈ Ioc (0:ℝ) y := ⟨ha.1,ha.2.trans (min_le_left _ _)⟩
  have hb' : b ∈ Ioc (0:ℝ) y := ⟨hb.1,hb.2.trans (min_le_left _ _)⟩
  rcases lt_or_gt_of_ne hu with h|h
  · have hop (z : ℝ) (hz : z ≤ min y (1/128)) : east u z = -east |u| z := by
      have hm := hz.trans (min_le_right _ _)
      rw [east,east,abs_of_neg h,neg_mul,sin_neg,
        smoothTransition.zero_of_nonpos (by linarith : 2*z-1 ≤ 0)]
      ring
    exact ⟨⟨b,hb',by rw [hop _ hb.2,hf,neg_neg]⟩,⟨a,ha',by rw [hop _ ha.2,he]⟩⟩
  rw [abs_of_pos h] at he hf
  exact ⟨⟨a,ha',he⟩,⟨b,hb',hf⟩⟩

theorem last_visit {X Y : ℝ → ℝ} (hw : Walk X Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, ∃ b > 0, ∀ r ∈ Ioc (0:ℝ) b, ∃ t ∈ times, Y t = r ∧ |X t-c| < ε := by
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) hw.2.1
    (show (0:ℝ) ∈ Icc (Y (-1)) (Y 1) by rw [hw.2.2.2.1,hw.2.2.2.2.2.1];norm_num)
  let K := {t ∈ times | Y t = 0}
  have hk : IsCompact K := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq hw.2.1 continuousOn_const) (fun _ h => h.1)
  obtain ⟨s,⟨hs,h₀⟩,hG⟩ := hk.exists_isGreatest ⟨a,ha,he⟩
  have hy1 := hw.2.2.2.2.2.1
  have h1 : s < 1 := hs.2.lt_of_ne fun h => by subst s;linarith
  obtain ⟨δ,hd,hclose⟩ := Metric.continuousWithinAt_iff.mp (hw.1 s hs) ε hε
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min h1 (lt_add_of_pos_right s hd))
  have hi := (lt_min_iff.mp hb').1.le
  have hl := (lt_min_iff.mp hb').2
  have hpos : 0 < Y b := by
    by_contra! h
    obtain ⟨t,ht,hz⟩ := intermediate_value_Icc hi (hw.2.1.mono (Icc_subset_Icc
      (hs.1.trans hb.le) le_rfl)) (show (0:ℝ) ∈ Icc (Y b) (Y 1) from ⟨h,by linarith⟩)
    exact (hb.trans_le ht.1).not_ge (hG ⟨⟨hs.1.trans (hb.le.trans ht.1),ht.2⟩,hz⟩)
  refine ⟨X s,Y b,hpos,?_⟩
  intro r hr
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc hb.le (hw.2.1.mono (Icc_subset_Icc hs.1 hi))
    (show r ∈ Icc (Y s) (Y b) from ⟨h₀.trans_le hr.1.le,hr.2⟩)
  have hm : t ∈ times := ⟨hs.1.trans ht.1,ht.2.trans hi⟩
  refine ⟨t,hm,ht',?_⟩
  rw [← Real.dist_eq]
  exact hclose hm (by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)];linarith [ht.2])

theorem no_crossing (hu : u ≠ 0) : 400 ∉ floors (raw u) := by
  rintro ⟨X,Y,hw,hf⟩
  obtain ⟨c,b,hb,h⟩ := last_visit hw (by norm_num : (0:ℝ)<1/16)
  have hv (r : ℝ) (hr : r ∈ Ioc (0:ℝ) b) : |east u r-c| < 1/8 := by
    obtain ⟨t,ht,rfl,hx⟩ := h r hr
    have hy := trap ⟨hr.1,(hw.2.2.2.2.2.2 t ht).2.2⟩ (hf t ht)
    rw [abs_lt] at hx hy ⊢
    constructor <;> linarith
  obtain ⟨⟨a,ha,hA⟩,⟨d,hd,hD⟩⟩ := two_sides hu hb
  have hp := abs_lt.mp (hv a ha)
  have hn := abs_lt.mp (hv d hd)
  linarith [hp.2,hn.1]

end Water.Last
