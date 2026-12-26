import Water.MarkedThree

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}


/-! Put the test directly in terms of the two heights, without
inverting the bump. Both readings have to be above the local base.
A missed bump and a full crest would also add to one. -/

def riseRatio (k H : ℝ) : ℝ := (H-foot k⁻¹)/extra k⁻¹

theorem riseRatio_add (hk : 128 ≤ k) (a : ℝ) :
    riseRatio k (foot k⁻¹ + extra k⁻¹ * bump a) = bump a := by
  have hx : 0 < extra k⁻¹ := extra_pos
    ⟨inv_pos.mpr (by linarith),(inv_lt_comm₀ (by linarith) (by norm_num)).mpr (by norm_num;linarith)⟩
  rw [riseRatio,add_sub_cancel_left,mul_div_cancel_left₀ _ hx.ne']

theorem riseRatio_val (hk : 128 ≤ k) (u : ℝ) :
    riseRatio k (tap k u) = bump (location u k⁻¹) := by
  rw [tap_at hk,riseRatio_add hk]

theorem pair_iff (ha : |a| < 1/16) (hb : |b| < 1/16) :
    1 ≤ bump a + bump b ↔ (16*a)^2+(16*b)^2 ≤ 1 := by
  have h₀ : 256*a^2 ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,by nlinarith [sq_abs a,abs_nonneg a]⟩
  have h₁ : 1-256*b^2 ∈ Icc (0:ℝ) 1 :=
    ⟨by nlinarith [sq_abs b,abs_nonneg b],by nlinarith⟩
  rw [bump,bump,reflected_step,show (1 ≤ 1 - S (256*a^2) + S (1-256*b^2)) ↔
    (S (256*a^2) ≤ S (1-256*b^2)) by constructor <;> intro <;> linarith,
    step_strict.le_iff_le h₀ h₁]
  constructor <;> intro <;> linarith

theorem pair_sum (hk : 128 ≤ k) (u : ℝ) :
    passes k (tap k u) (tap (k+spacing) u) ↔
      0 < riseRatio k (tap k u) ∧ 0 < riseRatio (k+spacing) (tap (k+spacing) u) ∧
      1 ≤ riseRatio k (tap k u) + riseRatio (k+spacing) (tap (k+spacing) u) := by
  have hj : 128 ≤ k+spacing := by linarith [spacing_ok.1]
  rw [riseRatio_val hk,riseRatio_val hj]
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    rw [← riseRatio_val hk,← riseRatio_val hj,ha.2,hb.2,riseRatio_add hk,riseRatio_add hj]
    exact ⟨Echo.positive_bump ha.1,Echo.positive_bump hb.1,(pair_iff ha.1 hb.1).mpr h⟩
  rintro ⟨h₀,h₁,h⟩
  have ha := bump_in h₀.ne'
  have hb := bump_in h₁.ne'
  exact ⟨_,_,⟨ha,tap_at hk u⟩,⟨hb,tap_at hj u⟩,(pair_iff ha hb).mp h⟩


theorem pair_eq (ha : |a| < 1/16) (hb : |b| < 1/16) :
    bump a + bump b = 1 ↔ (16*a)^2+(16*b)^2 = 1 := by
  have h₀ : 256*a^2 ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,by nlinarith [sq_abs a,abs_nonneg a]⟩
  have h₁ : 1-256*b^2 ∈ Icc (0:ℝ) 1 :=
    ⟨by nlinarith [sq_abs b,abs_nonneg b],by nlinarith⟩
  rw [bump,bump,reflected_step,show (1 - S (256*a^2) + S (1-256*b^2) = 1) ↔
    (S (256*a^2) = S (1-256*b^2)) by constructor <;> intro <;> linarith]
  constructor
  · intro he
    linarith [step_strict.injOn h₀ h₁ he]
  intro he
  congr 1
  linarith

theorem pair_exact (hk : Grid k) (hu : u ∈ Icc (97:ℝ) 100) :
    (0 < riseRatio k (tap k u) ∧ 0 < riseRatio (k+spacing) (tap (k+spacing) u) ∧
      riseRatio k (tap k u) + riseRatio (k+spacing) (tap (k+spacing) u) = 1) ↔ u = 199/2 := by
  rw [riseRatio_val (by linarith [hk.big] : 128 ≤ k),
    riseRatio_val (by linarith [hk.big,spacing_ok.1] : 128 ≤ k+spacing)]
  constructor
  · rintro ⟨ha,hb,h⟩
    have he : readSum k u = 1 := (pair_eq (bump_in ha.ne') (bump_in hb.ne')).mp h
    exact le_antisymm (le_of_not_gt fun h' => (sum_high hk h' hu.2).ne he.symm)
      (le_of_not_gt fun h' => (sum_low hk h').ne he)
  rintro rfl
  have ha := visible_on hk (le_refl _) (Or.inl rfl)
  have hb := visible_on hk (le_refl _) (Or.inr (Or.inl rfl))
  exact ⟨Echo.positive_bump ha,Echo.positive_bump hb,(pair_eq ha hb).mpr (sum_edge hk)⟩

theorem direct_heights (p : Plane) (hp : 0 < p.1) :
    ∃ k : ℝ, Grid k ∧ locationOK (p.1/2) k ∧ locationOK (p.1/2) (k+spacing) ∧
    ∀ t : ℝ, film t p ≠ reference p →
      let A := riseRatio k (film t (k⁻¹,0))
      let B := riseRatio (k+spacing) (film t ((k+spacing)⁻¹,0))
      (400 ∈ floors (film t) ↔ 0 < A ∧ 0 < B ∧ 1 ≤ A+B) ∧
      (Compass.index t = 199/2 ↔ 0 < A ∧ 0 < B ∧ A+B = 1) := by
  obtain ⟨k,hk,h₁,h₂,h⟩ := marked_pair p hp
  refine ⟨k,hk,h₁,h₂,fun t ht => ?_⟩
  have hd := half_pos hp
  dsimp only
  rw [h t ht,measure h₁ hd (changed ht).2,measure h₂ hd (changed ht).2]
  exact ⟨pair_sum (by linarith [hk.big]) _,(pair_exact hk (index_range t)).symm⟩


/-- Omitting the two positivity tests is genuinely misleading.
On every grid, some blocked dial has the same sum as the critical one. -/
theorem missed_close (hk : Grid k) :
    ∃ u ∈ Ioc (199/2:ℝ) 100, u ≤ 199/2+π/k ∧ riseRatio k (tap k u) = 1 ∧
      riseRatio (k+spacing) (tap (k+spacing) u) = 0 := by
  have hp : 0 < k := by linarith [hk.big]
  let n := ⌊(199/2)*k/π⌋₊+1
  have hn : 199/2*k < (n:ℝ)*π := by
    rw [← div_lt_iff₀ pi_pos]
    unfold n
    push_cast
    exact Nat.lt_floor_add_one _
  have hm : (n:ℝ)*π ≤ 199/2*k+π := by
    have ht := (le_div_iff₀ pi_pos).mp (Nat.floor_le (by positivity : 0 ≤ (199/2)*k/π))
    unfold n
    push_cast
    linarith
  let u : ℝ := n*π/k
  have h₁ : 199/2 < u := (lt_div_iff₀ hp).mpr hn
  have h₂ : u ≤ 100 := (div_le_iff₀ hp).mpr (by linarith [hk.big,pi_le_four])
  have hc : u ≤ 199/2+π/k := (div_le_iff₀ hp).mpr (by
    rw [add_mul,div_mul_cancel₀ _ hp.ne'];exact hm)
  have h₀ : 128 ≤ k := by linarith [hk.big]
  have hs : unitShift k u = 0 := by
    rw [fast_site h₀ (by linarith : 99 ≤ u),show k*u = n*π by unfold u;field_simp,
      sin_nat_mul_pi,mul_zero]
  have hl : location u k⁻¹ = 0 := by unfold unitShift at hs;linarith
  refine ⟨u,⟨h₁,h₂⟩,hc,?_,?_⟩
  · rw [riseRatio_val h₀,hl,bump]
    norm_num
  rw [riseRatio_val (by linarith [spacing_ok.1] : 128 ≤ k+spacing)]
  by_contra hx
  have he := bump_in hx
  have hi := sum_high hk h₁ h₂
  rw [readSum,hs,unitShift] at hi
  nlinarith [sq_abs (location u (k+spacing)⁻¹),abs_nonneg (location u (k+spacing)⁻¹)]


theorem missed_step (hk : Grid k) :
    ∃ u ∈ Ioc (199/2:ℝ) 100, riseRatio k (tap k u) = 1 ∧
      riseRatio (k+spacing) (tap (k+spacing) u) = 0 := by
  obtain ⟨u,hu,_,h⟩ := missed_close hk
  exact ⟨u,hu,h⟩

end Water.Track
