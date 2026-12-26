import Water.TwoStops

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}


/-! On the centreline choose the first reciprocal row at an integer
multiple of a full turn. All dials admitting a continuous crossing
then give a strictly positive bump at our first stop. -/

theorem slope_sin (x y : ℝ) : |sin x - sin y| ≤ |x-y| := by
  rw [Real.sin_sub_sin,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have h := abs_sin_le_abs (x := (x-y)/2)
  rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  have hg := mul_le_mul_of_nonneg_left (abs_cos_le_one ((x+y)/2))
    (show 0 ≤ 2*|sin ((x-y)/2)| by positivity)
  linarith

theorem choose_turn (M : ℝ) : ∃ k > M, 128 ≤ k ∧ sin (k*100) = 0 ∧
    sin (k*(199/2)) = 0 ∧ sin (√k) ∈ Icc (1/4:ℝ) (3/4) := by
  obtain ⟨L,hl,hg,_,hs⟩ := later_phase (π/6) (max M (1000^2))
  rw [sin_pi_div_six] at hs
  obtain ⟨hm,hb⟩ := max_lt_iff.mp hg
  have hl' : 1000 < L := by nlinarith
  obtain ⟨b,⟨hx,hy⟩,hz⟩ := node_near (v := 100) (by norm_num)
    (show 0 ≤ L^2/200 by positivity)
  let k := b*200
  have hk : L^2 ≤ k := by unfold k;linarith
  have hk' : k ≤ L^2+200 := by unfold k;linarith
  have hp : 0 < k := by linarith
  have hi : L ≤ √k := (le_sqrt (by linarith) hp.le).mpr hk
  have hi' : √k ≤ L+1/4 := sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  have h := slope_sin (√k) L
  rw [hs,abs_of_nonneg (sub_nonneg.mpr hi),abs_le] at h
  obtain ⟨n,hn⟩ := sin_eq_zero_iff.mp hz
  refine ⟨k,hm.trans_le hk,by linarith,?_,?_,by constructor <;> linarith [h.1,h.2]⟩
  · rw [sin_eq_zero_iff]
    refine ⟨200*n,?_⟩
    push_cast
    unfold k
    linarith
  rw [sin_eq_zero_iff]
  refine ⟨199*n,?_⟩
  push_cast
  unfold k
  linarith


theorem central (hu : u ≤ 199/2) (hk : 128 ≤ k)
    (hz : sin (k*(199/2)) = 0) (hs : sin (√k) ∈ Icc (1/4:ℝ) (3/4)) :
    |location u k⁻¹| < 1/16 := by
  rcases lt_or_ge u 99 with hl|hl
  · have hp : 0 < k := by linarith
    have hr : 4 ≤ √k := (le_sqrt (by norm_num) hp.le).mpr (by linarith)
    have ha := nonzero_amp hl (sqrt_pos_of_pos hp)
    rw [slow_at hl.le hk,abs_of_nonneg (mul_nonneg ha.le (show 0 ≤ sin (√k) by linarith [hs.1]))]
    exact (mul_le_mul (range_amp u hr).2 hs.2 (by linarith [hs.1]) (by norm_num)).trans_lt
      (by norm_num)
  rw [high_wave hl hk,waveAt]
  rcases hu.eq_or_lt with he|he
  · rw [he,hz];norm_num
  rw [abs_div,abs_mul,abs_of_nonneg (Thread.gain_bound u).1,
    abs_of_nonneg (by norm_num : (0:ℝ)≤8)]
  linarith [mul_le_mul_of_nonneg_left (abs_sin_le_one (k*u)) (Thread.gain_bound u).1,
    (Thread.dial_lt u).mpr he]


def tap (k u : ℝ) := landscape u (k⁻¹,0)

theorem folded (hk : 128 ≤ k) (hx : |location u k⁻¹| < 1/16)
    (he : tap k u = tap k v) : |location u k⁻¹| = |location v k⁻¹| := by
  rcases lt_trichotomy |location u k⁻¹| |location v k⁻¹| with h|h|h
  · have hh := closer (u := u) (v := v) hk (by norm_num : |(0:ℝ)| ≤ 1/8)
      (by simpa using hx) (by simpa using h)
    exact (hh.ne he.symm).elim
  · exact h
  have hh := closer (u := v) (v := u) hk (by norm_num : |(0:ℝ)| ≤ 1/8)
    (by simpa using h.trans hx) (by simpa using h)
  exact (hh.ne he).elim

def lit (k z : ℝ) : Set ℝ :=
  {u | u ∈ Icc (97:ℝ) 100 ∧ tap k u = z ∧ |location u k⁻¹| < 1/16}

theorem lit_finite (hk : 128 ≤ k) (z : ℝ)
    (hf : ∀ a : ℝ, {u | u ∈ Icc (97:ℝ) 100 ∧ location u k⁻¹ = a}.Finite) :
    (lit k z).Finite := by
  rcases (lit k z).eq_empty_or_nonempty with h|⟨v,_,hv,_⟩
  · rw [h];exact finite_empty
  refine ((hf (location v k⁻¹)).union (hf (-location v k⁻¹))).subset ?_
  rintro u ⟨hu,he,hh⟩
  rcases abs_eq_abs.mp (folded hk hh (he.trans hv.symm)) with hn|hn
  · exact Or.inl ⟨hu,hn⟩
  exact Or.inr ⟨hu,hn⟩

end Water.Track
