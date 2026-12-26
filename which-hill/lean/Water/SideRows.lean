import Water.Germ

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}


/-! An arbitrary dry walk need not visit the centre of the join.
Two different dials nevertheless force their centres to have different
midpoints of both signs on rows arbitrarily near that join. -/

def total (u v k : ℝ) := location u k⁻¹ + location v k⁻¹
def unequal (u v k : ℝ) := location u k⁻¹ ≠ location v k⁻¹
def changes (u v : ℝ) : Prop :=
  ∀ M : ℝ, (∃ k > M, unequal u v k ∧ 0 < total u v k) ∧
    (∃ k > M, unequal u v k ∧ total u v k < 0)

theorem slow_changes (hu : 97 ≤ u) (hv : v < 99) (h : u < v) : changes u v := by
  have step (L : ℝ) (hl : 4 ≤ L) (hk : 128 ≤ L^2) :
      location v (L^2)⁻¹ = amplitude v L*sin L ∧
      location u (L^2)⁻¹ = amplitude u L*sin L ∧
      0 < amplitude v L ∧ amplitude v L < amplitude u L := by
    have hL : 0 < L := by linarith
    exact ⟨low_wave hv.le hL hk,low_wave (h.trans hv).le hL hk,nonzero_amp hv hL,
      (decreasing hL) ⟨hu,(h.trans hv).le⟩ ⟨hu.trans h.le,hv.le⟩ h⟩
  intro M
  constructor
  · obtain ⟨L,hl,hm,hk,hs⟩ := later_phase (π/2) M
    obtain ⟨h₁,h₂,h₃,h₄⟩ := step L hl hk
    refine ⟨L^2,hm,?_⟩
    rw [unequal,total,h₁,h₂,hs,sin_pi_div_two]
    exact ⟨ne_of_gt (by linarith),by linarith⟩
  · obtain ⟨L,hl,hm,hk,hs⟩ := later_phase (π/2+π) M
    obtain ⟨h₁,h₂,h₃,h₄⟩ := step L hl hk
    refine ⟨L^2,hm,?_⟩
    rw [unequal,total,h₁,h₂,hs,sin_add_pi,sin_pi_div_two]
    exact ⟨ne_of_lt (by linarith),by linarith⟩

theorem weak_node (hu : u < 99) (hv : 99 ≤ v) (hl : 4 ≤ L) (hk : 128 ≤ L^2)
    (hc : cos L = 0) :
    ∃ k ≥ L^2, location v k⁻¹ = 0 ∧
      ∃ a > (0:ℝ), location u k⁻¹ = a*sin L := by
  obtain ⟨k,⟨hx,hy⟩,hz⟩ := node_near hv (sq_nonneg L)
  have hk' := hk.trans hx
  have hL : 0 < L := by linarith
  have hp : 0 < k := by linarith
  have h₁ : L ≤ √k := (le_sqrt hL.le hp.le).mpr hx
  have h₂ : √k ≤ L+1 := (sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩)
  have hb : 1-(√k-L)^2/2 ≤ cos (√k-L) := one_sub_sq_div_two_le_cos
  have hi : 0 < cos (√k-L) := by nlinarith
  have he := low_wave hu.le (sqrt_pos_of_pos hp)
    (show 128 ≤ (√k)^2 by rwa [sq_sqrt hp.le])
  rw [sq_sqrt hp.le] at he
  refine ⟨k,hx,?_,_,mul_pos (nonzero_amp hu (sqrt_pos_of_pos hp)) hi,?_⟩
  · rw [high_wave hv hk',waveAt,hz];ring
  have : sin (√k) = cos (√k-L) * sin L := by
    conv_lhs => rw [show √k = √k-L+L by ring,sin_add,hc]
    ring
  rw [he,this,mul_assoc]

theorem mixed_changes (hu : u < 99) (hv : 99 ≤ v) : changes u v := by
  intro M
  constructor
  · obtain ⟨L,hl,hm,hk,hs⟩ := later_phase (π/2) M
    rw [sin_pi_div_two] at hs
    obtain ⟨k,hx,h₁,a,ha,h₂⟩ := weak_node hu hv hl hk
      (by nlinarith [sin_sq_add_cos_sq L])
    refine ⟨k,hm.trans_le hx,?_⟩
    rw [unequal,total,h₁,h₂,hs]
    exact ⟨ne_of_gt (by linarith),by linarith⟩
  · obtain ⟨L,hl,hm,hk,hs⟩ := later_phase (π/2+π) M
    rw [sin_add_pi,sin_pi_div_two] at hs
    obtain ⟨k,hx,h₁,a,ha,h₂⟩ := weak_node hu hv hl hk
      (by nlinarith [sin_sq_add_cos_sq L])
    refine ⟨k,hm.trans_le hx,?_⟩
    rw [unequal,total,h₁,h₂,hs]
    exact ⟨ne_of_lt (by linarith),by linarith⟩


theorem two_nodes (hu : 99 ≤ u) (hv : v ≤ 100) (h : u < v) (M : ℝ) :
    (∃ k > M, 128 ≤ k ∧ sin (k*u) = 0 ∧ 0 < sin (k*v)) ∧
      (∃ k > M, 128 ≤ k ∧ sin (k*u) = 0 ∧ sin (k*v) < 0) := by
  have hp : 0 < u := by linarith
  let b := π/u
  have h₀ : 0 < b := by unfold b;positivity
  have h₁ : b < 1 := (div_lt_iff₀ hp).mpr (by linarith [pi_le_four])
  have hn : cos (b*v) < 0 := by
    apply cos_neg_of_pi_div_two_lt_of_lt
    · unfold b
      rw [div_mul_eq_mul_div]
      apply (lt_div_iff₀ hp).mpr
      nlinarith [pi_pos,mul_pos pi_pos hp,mul_lt_mul_of_pos_left h pi_pos]
    · unfold b
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ hp).mpr
      nlinarith [mul_lt_mul_of_pos_left (show v < 3*u/2 by linarith) pi_pos]
  obtain ⟨k,hk,_,hz,hg⟩ := consecutive hu v (max M 128+1)
  have ha : M+1 < k := by linarith [le_max_left M (128:ℝ)]
  have hf : 128+1 < k := by linarith [le_max_right M (128:ℝ)]
  have he : sin (k*v) ≠ 0 :=
    abs_pos.mp ((half_pos (gap_sin hu hv h)).trans_le hg)
  have hz₁ : sin ((k+b)*u) = 0 := by
    rw [add_mul,show b*u=π from div_mul_cancel₀ _ hp.ne',sin_add_pi,hz,neg_zero]
  have hz₂ : sin ((k-b)*u) = 0 := by
    rw [sub_mul,show b*u=π from div_mul_cancel₀ _ hp.ne',sin_sub,hz,sin_pi];ring
  have hid : sin ((k+b)*v)+sin ((k-b)*v) = 2*sin (k*v)*cos (b*v) := by
    rw [add_mul,sub_mul,sin_add,sin_sub];ring
  rcases he.lt_or_gt with hneg|hpos
  · refine ⟨?_,k,by linarith,by linarith,hz,hneg⟩
    by_cases hx : 0 < sin ((k+b)*v)
    · exact ⟨k+b,by linarith,by linarith,hz₁,hx⟩
    exact ⟨k-b,by linarith,by linarith,hz₂,
      by linarith [mul_pos_of_neg_of_neg hneg hn]⟩
  · refine ⟨⟨k,by linarith,by linarith,hz,hpos⟩,?_⟩
    by_cases hx : sin ((k+b)*v) < 0
    · exact ⟨k+b,by linarith,by linarith,hz₁,hx⟩
    exact ⟨k-b,by linarith,by linarith,hz₂,
      by linarith [mul_neg_of_pos_of_neg hpos hn]⟩

theorem fast_changes (hu : 99 ≤ u) (hv : v ≤ 100) (h : u < v) : changes u v := by
  have hg : 0 < Thread.gain v := smoothTransition.pos_of_pos (by linarith : 0 < v-99)
  intro M
  obtain ⟨⟨i,hi,hi',hz,hp⟩,⟨j,hj,hj',hw,hn⟩⟩ := two_nodes hu hv h M
  constructor
  · refine ⟨i,hi,?_⟩
    rw [unequal,total,high_wave hu hi',high_wave (hu.trans h.le) hi',waveAt,waveAt,hz]
    exact ⟨ne_of_lt (by linarith [mul_pos hg hp]),by linarith [mul_pos hg hp]⟩
  · refine ⟨j,hj,?_⟩
    rw [unequal,total,high_wave hu hj',high_wave (hu.trans h.le) hj',waveAt,waveAt,hw]
    exact ⟨ne_of_gt (by linarith [mul_neg_of_pos_of_neg hg hn]),
      by linarith [mul_neg_of_pos_of_neg hg hn]⟩

theorem both_signs (hu : u ∈ Icc (97:ℝ) 100) (hv : v ∈ Icc (97:ℝ) 100)
    (h : u < v) : changes u v := by
  rcases lt_or_ge v 99 with hx|hx
  · exact slow_changes hu.1 hx h
  rcases lt_or_ge u 99 with hy|hy
  · exact mixed_changes hy hx
  exact fast_changes hy hv.2 h

end Water.Track
