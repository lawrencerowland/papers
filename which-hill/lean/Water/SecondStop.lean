import Water.PhaseChoice

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}


/-! One common second row separates an entire finite shortlist in
spite of reflection at a known, possibly winding, lateral position. -/

variable {U : Set ℝ} {K : ℕ × ℕ → ℝ} {P : ℝ → ℝ}

theorem slow_at (hu : u ≤ 99) (hk : 128 ≤ k) :
    location u k⁻¹ = amplitude u (√k) * sin (√k) := by
  have hp : 0 < k := by linarith
  have hh := low_wave hu (sqrt_pos_of_pos hp) (by rwa [sq_sqrt hp.le])
  rwa [sq_sqrt hp.le] at hh

theorem centre_limit (hK : Tendsto K later atTop)
    (hs : Tendsto (fun n => sin (√(K n))) later (𝓝 (sin a)))
    (hq : Tendsto (fun n => sin (K n*u)) later (𝓝 (sin (d*u)))) :
    Tendsto (fun n => location u (K n)⁻¹) later (𝓝 (aim a d u)) := by
  unfold aim
  split
  next hu =>
    have hr : Tendsto (fun n => √(K n)) later atTop := by
      refine tendsto_atTop.mpr fun b => ?_
      filter_upwards [hK.eventually (eventually_ge_atTop (b^2))] with n hn
      exact le_trans (le_abs_self b) ((le_sqrt (abs_nonneg b)
        ((sq_nonneg b).trans hn)).mpr (by rwa [sq_abs]))
    have hb := ((hr.inv_tendsto_atTop.const_mul (RootRidge.bonus u)).const_add 1).const_mul
      (RootRidge.gain u)
    have hh := (hb.div_const 16).mul hs
    rw [mul_zero,add_zero,mul_one,div_mul_eq_mul_div] at hh
    refine hh.congr' ?_
    filter_upwards [hK.eventually (eventually_ge_atTop 128)] with n hn
    exact (slow_at hu.le hn).symm
  next hu =>
    refine ((hq.const_mul (Thread.gain u)).div_const 8).congr' ?_
    filter_upwards [hK.eventually (eventually_ge_atTop 128)] with n hn
    exact (high_wave (le_of_not_gt hu) hn).symm

theorem avoid_alias (hu : u ∈ Icc (97:ℝ) 100) (hv : v ∈ Icc (97:ℝ) 100)
    (h : u < v) (hK : Tendsto K later atTop)
    (hs : Tendsto (fun n => sin (√(K n))) later (𝓝 (sin a)))
    (ha : 0 < sin a) (hd : d ∈ Ioo (0:ℝ) (π/200))
    (hx : Tendsto (fun n => location u (K n)⁻¹) later (𝓝 (aim a d u)))
    (hy : Tendsto (fun n => location v (K n)⁻¹) later (𝓝 (aim a d v)))
    (hb : u < 99 → 99 ≤ v → aim a d v < aim a d u) :
    ∀ᶠ n in later, unequal u v (K n) := by
  rcases lt_or_ge v 99 with h₁|h₁
  · filter_upwards [hs.eventually_const_lt ha,hK.eventually (eventually_ge_atTop 128)]
      with n hn hk
    have hp : 0 < K n := by linarith
    rw [unequal,slow_at (h.trans h₁).le hk,slow_at h₁.le hk]
    exact ne_of_gt (mul_lt_mul_of_pos_right ((decreasing (sqrt_pos_of_pos hp))
      ⟨hu.1,(h.trans h₁).le⟩ ⟨hv.1,h₁.le⟩ h) hn)
  rcases lt_or_ge u 99 with h₂|h₂
  · exact (hy.eventually_lt hx (hb h₂ h₁)).mono fun _ h => ne_of_gt h
  have he : aim a d u < aim a d v := by
    rw [aim,aim,if_neg h₂.not_gt,if_neg h₁.not_gt]
    exact fast_increasing ⟨h₂,hu.2⟩ ⟨h₁,hv.2⟩ hd h
  exact (hx.eventually_lt hy he).mono fun _ h => ne_of_lt h


theorem second_row (hf : U.Finite) (hi : U ⊆ Icc (97:ℝ) 100)
    (hp : Tendsto P atTop (𝓝 c)) (M : ℝ) :
    ∃ k > M, (∀ u ∈ U, |location u k⁻¹| < 1/16) ∧
      ∀ u ∈ U, ∀ v ∈ U, u < v →
      unequal u v k ∧ 2*P k ≠ total u v k := by
  let r : ℝ := if 0 < c then min c (1/16) else 1/16
  have hr : 0 < r := by unfold r;split;exact lt_min (by assumption) (by norm_num);norm_num
  have h₁ : r ≤ 1/16 := by unfold r;split;exact min_le_right _ _;exact le_rfl
  have h₂ (h : 0 < c) : r ≤ c := by rw [show r=min c (1/16) from if_pos h];exact min_le_left _ _
  obtain ⟨a,d,ha,hd,hsz,hb⟩ := small_phases hf r
  have hc (u : ℝ) (hu : u ∈ U) (h : 0 < c) := (hsz u hu hr).trans_le (h₂ h)
  obtain ⟨K,hK,hs,hq⟩ := sync hf a d
  have hl (u : ℝ) (hu : u ∈ U) := centre_limit hK hs (hq u hu)
  have hsm : ∀ᶠ n in later, ∀ u ∈ U, |location u (K n)⁻¹| < 1/16 := by
    refine hf.eventually_all.mpr fun u hu => (hl u hu).abs.eventually_lt_const ?_
    rw [abs_of_nonneg (aim_positive (hi hu) ha hd).1]
    exact (hsz u hu hr).trans_le h₁
  have hall : ∀ᶠ n in later, ∀ u ∈ U, ∀ v ∈ U, u < v →
      unequal u v (K n) ∧ 2*P (K n) ≠ total u v (K n) := by
    refine hf.eventually_all.mpr fun u hu => hf.eventually_all.mpr fun v hv => ?_
    by_cases h : u < v
    · have hn := aim_total (hi hu) (hi hv) h ha hd (hc u hu) (hc v hv)
      have hg := (((hp.comp hK).const_mul 2).sub ((hl u hu).add (hl v hv))).eventually_ne
        (sub_ne_zero.mpr hn)
      filter_upwards [hg,avoid_alias (hi hu) (hi hv) h hK hs ha hd (hl u hu)
        (hl v hv) (hb u hu v hv)] with n h₁ h₂ _
      exact ⟨h₂,sub_ne_zero.mp h₁⟩
    exact Eventually.of_forall fun _ h' => (h h').elim
  obtain ⟨n,hn⟩ := (eventually_curry_iff.mp
    ((hK.eventually (eventually_gt_atTop M)).and (hsm.and hall))).exists
  obtain ⟨m,hm,he⟩ := hn.exists
  exact ⟨K (n,m),hm,he⟩

end Water.Track
