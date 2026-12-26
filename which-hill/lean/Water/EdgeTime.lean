import Water.TapPair

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}


/-! A single further observation, even an entire height column, can
fail after a known discrepancy. These short time intervals make the
dial cycle several times just as a particular column starts moving. -/

theorem mask_small :
    Tendsto (fun k : ℝ => k*S (100/k)) atTop (𝓝 0) := by
  let f (x : ℝ) := S (100*x)
  have hf : DifferentiableAt ℝ f 0 := by unfold f; fun_prop
  have hl : HasDerivWithinAt f 0 (Iic 0) 0 :=
    (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr (fun _ hx =>
      smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hx))
      (by simp [f])
  have he := hf.hasDerivAt
  rw [← he.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0),
    hl.derivWithin (uniqueDiffWithinAt_Iic 0)] at he
  have hh := he.tendsto_slope_zero.comp
    (tendsto_inv_atTop_nhdsGT_zero.mono_right (nhdsGT_le_nhdsNE 0))
  simpa [Function.comp_def,f,div_eq_mul_inv] using hh

def moment (k r : ℝ) := (2*k-r)⁻¹

def readingAt (r : ℝ) := Movie.dial (sin r)

structure Window (k : ℝ) : Prop where
  big : 1000 < k
  small : k*S (100/k) < 1/2
  phase : sin (k*99) = 1
  dial : ∀ r : ℝ, Movie.setting (moment k r) = readingAt r

theorem window (M : ℝ) : ∃ k > M, Window k := by
  obtain ⟨c,hc⟩ := eventually_atTop.mp (mask_small.eventually_lt_const
    (by norm_num : (0:ℝ)<1/2))
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1000 (max M c)/(2*π))
  have h := (div_lt_iff₀ (by positivity : (0:ℝ)<2*π)).mp hn
  let k := 3*π/2+n*(2*π)
  have hi : max 1000 (max M c) < k := by unfold k; linarith [pi_pos]
  obtain ⟨hb,hm⟩ := max_lt_iff.mp hi
  obtain ⟨hm',hh⟩ := max_lt_iff.mp hm
  refine ⟨k,hm',hb,hc _ hh.le,?_,fun r => ?_⟩
  · rw [show k*99 = π/2 + (↑(74+99*n:ℕ):ℝ)*(2*π) by unfold k;push_cast;ring,
      sin_add_nat_mul_two_pi,sin_pi_div_two]
  rw [Movie.setting,moment,inv_inv,show 2*k-r=π-r+(↑(1+2*n:ℕ):ℝ)*(2*π) by
    unfold k;push_cast;ring,sin_add_nat_mul_two_pi,sin_pi_sub]
  rfl


def season := Icc (1:ℝ) 100

def firstEdge := arcsin (2/3) + 8*π
def nextEdge := arcsin (2/3) + 12*π

theorem order_turns : 12 < firstEdge ∧ firstEdge < 10*π ∧ 10*π < nextEdge ∧ nextEdge < 100 := by
  unfold firstEdge nextEdge
  have hi := arcsin_le_pi_div_two (2/3)
  have hj := neg_pi_div_two_le_arcsin (2/3)
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [half_turn,pi_le_four]

theorem repeated : readingAt firstEdge = 199/2 ∧ readingAt nextEdge = 199/2 ∧
    readingAt (10*π) = 197/2 := by
  have h₁ := sin_add_nat_mul_two_pi (arcsin (2/3)) 4
  have h₂ := sin_add_nat_mul_two_pi (arcsin (2/3)) 6
  have h₃ := sin_nat_mul_pi 10
  norm_num at h₁ h₂ h₃
  unfold firstEdge nextEdge readingAt Movie.dial
  rw [show 8*π = 4*(2*π) by ring,show 12*π=6*(2*π) by ring,h₁,h₂,h₃,
    sin_arcsin (by norm_num : (-1:ℝ) ≤ 2/3) (by norm_num)]
  norm_num

theorem after_edge : ∀ᶠ r in 𝓝[>] firstEdge, 199/2 < readingAt r := by
  have hx := arcsin_lt_pi_div_two.mpr (by norm_num : (2:ℝ)/3 < 1)
  have hp : firstEdge < 8*π+π/2 := by unfold firstEdge;linarith
  filter_upwards [Ioo_mem_nhdsGT hp] with r hr
  have h₁ : arcsin (2/3) < r-8*π := by
    have he := hr.1
    unfold firstEdge at he; linarith
  have ha := neg_pi_div_two_le_arcsin (2/3)
  have hi := strictMonoOn_sin ⟨ha,hx.le⟩ ⟨ha.trans h₁.le,by linarith [hr.2]⟩ h₁
  rw [sin_arcsin (by norm_num : (-1:ℝ) ≤ 2/3) (by norm_num)] at hi
  have he := sin_add_nat_mul_two_pi (r-8*π) 4
  rw [show r-8*π+(↑(4:ℕ):ℝ)*(2*π)=r by norm_num;ring] at he
  unfold readingAt Movie.dial
  linarith

theorem sample_turn (hu : u ∈ Icc (97:ℝ) 100) :
    (∃ r ∈ Icc (1:ℝ) 12, readingAt r = u) ∧
    (∃ r ∈ season, firstEdge < r ∧ readingAt r = u) := by
  let a := (2*u-197)/3
  have ha : sin (arcsin a) = a := sin_arcsin (by unfold a;linarith [hu.1])
    (by unfold a;linarith [hu.2])
  have hr (n : ℕ) : readingAt (arcsin a+n*(2*π)) = u := by
    rw [readingAt,sin_add_nat_mul_two_pi,ha,Movie.dial]
    unfold a;ring
  have hx := neg_pi_div_two_le_arcsin a
  have hy := arcsin_le_pi_div_two a
  refine ⟨⟨_,?_,hr 1⟩,⟨_,?_,?_,hr 8⟩⟩
  · constructor <;> push_cast <;> linarith [half_turn,pi_le_four]
  · constructor <;> push_cast <;> linarith [half_turn,pi_le_four]
  unfold firstEdge
  push_cast
  linarith [half_turn,arcsin_le_pi_div_two (2/3)]


theorem reading_range (r : ℝ) : readingAt r ∈ Icc (97:ℝ) 100 := by
  unfold readingAt Movie.dial
  exact ⟨by linarith [neg_one_le_sin r],by linarith [sin_le_one r]⟩

theorem moment_bounds (hk : Window k) (hr : r ∈ season) :
    moment k r ∈ Ioo (0:ℝ) k⁻¹ := by
  unfold moment
  exact ⟨inv_pos.mpr (by linarith [hr.2,hk.big]),
    inv_strictAnti₀ (by linarith [hk.big]) (by linarith [hr.2,hk.big])⟩

theorem moment_later (hk : Window k) {s : ℝ} (hs : s ≤ 100) (h : r < s) :
    moment k r < moment k s := by
  unfold moment
  exact inv_strictAnti₀ (by linarith [hk.big]) (by linarith)

theorem moment_dial (hk : Window k) (hr : r ∈ season) :
    Compass.index (moment k r) = readingAt r :=
  (if_pos (moment_bounds hk hr).1).trans (hk.dial r)

end Water.Track
