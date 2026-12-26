import Water.Fare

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


open SixCases
/-! Express the two estimates on the same scale. d is extra descent
in metres, 0 ≤ d < 1. A zero allowance contributes zero to the
denominator, as does the unreduced swing at u = 98. -/

def rootLog (d : ℝ) := (log (1/d)) ^ ((1:ℝ)/6)
def slack (d : ℝ) := if 0 < d then (rootLog d)⁻¹ else 0
def width (u d : ℝ) := max (√(1-gain u)) (slack d)

theorem log_height (hd : d ∈ Ioo (0:ℝ) 1) :
    0 < rootLog d ∧ d = exp (-(rootLog d)^6) := by
  have hl : 0 < log (1/d) := log_pos ((lt_div_iff₀ hd.1).mpr (by linarith [hd.2]))
  have he : rootLog d ^ 6 = log (1/d) := by
    rw [rootLog,← Real.rpow_mul_natCast hl.le]
    norm_num
  rw [he,exp_neg,exp_log (one_div_pos.mpr hd.1),one_div,inv_inv]
  exact ⟨Real.rpow_pos_of_pos hl _,rfl⟩

theorem height_cut (hd : d ∈ Ico (0:ℝ) 1) (hw : 0 < width u d) :
    d ≤ exp (-((width u d)⁻¹^6)) := by
  rcases hd.1.eq_or_lt with rfl|he
  · exact (exp_pos _).le
  obtain ⟨hp,h⟩ := log_height ⟨he,hd.2⟩
  have hh : (rootLog d)⁻¹ ≤ width u d := by
    unfold width
    rw [slack,if_pos he]
    exact le_max_right ..
  refine h.le.trans (exp_le_exp.mpr (neg_le_neg ?_))
  exact pow_le_pow_left₀ (by positivity) ((inv_le_comm₀ hp hw).mp hh) 6

theorem lower_scale {r : ℝ} (hd : d ∈ Ico (0:ℝ) 1)
    (hw : r = width u d) (hp : 0 < r) :
    1-gain u ≤ toll (1/(128*r)) ∧ d ≤ fine (1/(128*r)) := by
  have hm : √(1-gain u) ≤ r := hw.symm ▸ (show √(1-gain u) ≤ width u d from le_max_left ..)
  have hh : d ≤ exp (-(r⁻¹^6)) := by rw [hw];exact height_cut hd (hw ▸ hp)
  constructor
  · rw [toll,one_div,inv_inv]
    linarith [(sqrt_le_iff.mp hm).2]
  refine hh.trans (exp_le_exp.mpr ?_)
  field_simp
  norm_num

theorem upper_scale {r H : ℝ} (hH : 4 ≤ H) (hd : d ∈ Ico (0:ℝ) 1)
    (hw : r = width u d) (hp : 0 < r) :
    (H/(H/r))^2 ≤ 1-gain u ∨ ticket (H/r) ≤ d := by
  have hh : 0 < H := by linarith
  rcases (max_choice (√(1-gain u)) (slack d)) with h|h
  · left
    have he : r = √(1-gain u) := hw.trans h
    rw [show H/(H/r) = r by field_simp, he,sq_sqrt (sub_nonneg.mpr (gain_bound u).2)]
  right
  have he : r = slack d := hw.trans h
  have he' : 0 < d := by
    by_contra hn
    rw [slack,if_neg hn] at he
    exact hp.ne' he
  obtain ⟨hr,ht⟩ := log_height ⟨he',hd.2⟩
  rw [slack,if_pos he'] at he
  refine le_trans ?_ ht.ge
  rw [ticket,exp_le_exp,neg_le_neg_iff,he,div_inv_eq_mul,mul_pow]
  have h₆ := pow_le_pow_left₀ (by norm_num) hH 6
  linarith [mul_le_mul_of_nonneg_right h₆ (pow_nonneg hr.le 6),pow_nonneg hr.le 6]


/-- The sharp order, with both parameters free and with an attained
minimum for each nonzero width. The two constants are uniform. -/
theorem sharp :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ u ∈ Icc (98:ℝ) 99, ∀ d ∈ Ico (0:ℝ) 1,
      width u d ∈ Ioc (0:ℝ) (1/512) →
      ∃ r, IsLeast {z | limited (landscape u) 400 (400+d) z} r ∧
        c / width u d ≤ r ∧ r ≤ C / width u d := by
  obtain ⟨k,hk,hl⟩ := lower
  obtain ⟨H,hH,L,hL,hh⟩ := upper
  have hp : 0 < H := by linarith
  refine ⟨k/128,by positivity,L*H,by positivity,fun u hu d hd hw => ?_⟩
  have h₁ := hw.1
  have hn : H ≤ H/width u d :=
    (le_div_iff₀ h₁).mpr (mul_le_of_le_one_right hp.le (by linarith [hw.2]))
  have ht := hh _ hn u hu d hd.1 (upper_scale hH hd rfl h₁)
  obtain ⟨r,hr⟩ := shortest (peaks u).1.smooth.continuous (limited_paid ht)
  have h₄ : 4 ≤ 1/(128*width u d) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith [hw.2])
  obtain ⟨hc,he⟩ := lower_scale hd rfl h₁
  refine ⟨r,hr,?_,(hr.2 ht).trans_eq (by ring)⟩
  exact le_trans (le_of_eq (by ring)) (hl _ h₄ u hu d r hc he hr.1)

end Water.Fare
