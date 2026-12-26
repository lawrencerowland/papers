import Water.Cogs

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.RootRidge
open Paired Paired.Sard

open Last
open Echo

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}

/-! At phase t + 2πn the longitudinal coordinate is its inverse square. -/

def atTurn (t : ℝ) (n : ℕ) := (t+n*(2*π))⁻¹^2

theorem late (hy : 0 < y) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t ≥ (0:ℝ), atTurn t n ∈ Ioc (0:ℝ) y := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((√y)⁻¹/(2*π))
  refine ⟨N,fun n hn t ht => ?_⟩
  have hp : 0 < (√y)⁻¹ := by positivity
  have h := (div_lt_iff₀ (by positivity : 0 < 2*π)).mp
    (hN.trans_le (show (N:ℝ) ≤ n by exact_mod_cast hn))
  have hk : (√y)⁻¹ < t+n*(2*π) := by linarith
  have hh := hp.trans hk
  have hv : (t+n*(2*π))⁻¹ ≤ √y := (inv_le_inv₀ hh hp).mpr hk.le |>.trans_eq (inv_inv _)
  exact ⟨by unfold atTurn;positivity,(pow_le_pow_left₀ (by positivity) hv 2).trans_eq
    (sq_sqrt hy.le)⟩

theorem reads {n : ℕ} (ht : 0 ≤ t) (hp : 0 < atTurn t n) :
    phase (atTurn t n) = t+n*(2*π) := by
  have h : 0 < t+n*(2*π) := by
    refine lt_of_le_of_ne (by positivity) ?_
    intro he
    simp [atTurn,← he] at hp
  rw [phase,atTurn,sqrt_sq (by positivity)]
  field_simp

theorem earlier_turn {m n : ℕ} (ht : 0 < t)
    (h : t+m*(2*π) ≤ r+n*(2*π)) : atTurn r n ≤ atTurn t m :=
  pow_le_pow_left₀ (inv_nonneg.mpr ((show 0 < t+m*(2*π) by positivity).le.trans h))
    (inv_anti₀ (by positivity) h) 2

def surplus (u y : ℝ) := q y*sample u y*Echo.crest y - q y ^ 2 * base y

theorem actual_sample (u : ℝ) (hy : y ∈ Ioc (0:ℝ) (1/128)) :
    surplus u y = bank u (drift u y,y)-400 := by
  have hp := hy.1
  have hx := (drift_in u y).trans (by norm_num : (3:ℝ)/16 ≤ 8/5)
  have ht (z : ℝ) : S z = expNegInvGlue z * den z := by
    rw [smoothTransition,div_eq_mul_inv,den]
  rw [surplus,sample_eq _ hy.2,bank,right_side _ _ hp.le,taper_full hx,one_mul,
    ground_right hp.le,row,extra,smoothTransition.zero_of_nonpos
      (by linarith [hy.2] : y-1 ≤ 0),ht,ht,ht,(q_powers hp).1,(q_powers hp).2]
  unfold Echo.crest base q
  ring

theorem q_rate (hy : 0 < y) : HasDerivAt q (q y/(4*y^2)) y := by
  have h : HasDerivAt (fun t : ℝ => 4*t) 4 y := by
    simpa using (hasDerivAt_id' y).const_mul 4
  convert (glue_deriv _).comp y h using 1
  unfold q
  field_simp

theorem uphill (u : ℝ) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), DifferentiableAt ℝ (surplus u) y ∧ 0 < deriv (surplus u) y := by
  have hd : 0 < deriv Echo.crest 0 := by
    rw [crest_at_zero.deriv]
    exact mul_pos (by norm_num) (den_pos _)
  have hj : 0 < Echo.crest 0 - correction 0 := by rw [correction_zero,sub_zero];exact crest_pos
  have hc := crest_smooth.continuous
  filter_upwards [self_mem_nhdsWithin,reserve u,
    (hc.continuousWithinAt (x:=0)).eventually (lt_mem_nhds crest_pos),
    ((hc.sub correction_cont).continuousWithinAt (x := 0)).eventually (lt_mem_nhds hj),
    ((crest_smooth.continuous_deriv (by simp)).continuousWithinAt (x := 0)).eventually
      (lt_mem_nhds hd)] with y hy he hz hj' hd'
  have hp : 0 < y := hy
  have hs := sample_rate u hp
  have hf := (((q_rate hp).fun_mul hs.differentiableAt.hasDerivAt).fun_mul
    (crest_smooth.differentiable (by simp) y).hasDerivAt).fun_sub (cost_derivative y)
  change 0 < Echo.crest y at hz
  change 0 < Echo.crest y-correction y at hj'
  change 0 < deriv Echo.crest y at hd'
  refine ⟨hf.differentiableAt,?_⟩
  have hq := q_pos hp
  have hh : q y ≤ q y/(4*y^2)*sample u y + q y*deriv (sample u) y := by
    convert mul_le_mul_of_nonneg_left he hq.le using 1 <;> ring
  have hn : 0 ≤ sample u y := (bump_bound _).1
  unfold surplus
  rw [hf.deriv]
  linarith [mul_le_mul_of_nonneg_right hh hz.le,
    mul_nonneg (mul_nonneg hq.le hn) hd'.le,mul_pos hq hj']

theorem exit_row (u : ℝ) : ∃ r ∈ Ioo (0:ℝ) 1,
    centre u r = 0 ∧ drift u r = 0 ∧
    MonotoneOn (fun y => bank u (drift u y,y)) (Icc 0 r) := by
  obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (uphill u)
  obtain ⟨N,hn⟩ := late (lt_min hδ (by norm_num : (0:ℝ)<1/128))
  let r := atTurn 0 N
  have hr : r ∈ Ioc (0:ℝ) (min δ (1/128)) := hn N le_rfl _ le_rfl
  have hl := hr.2.trans (min_le_right _ _)
  refine ⟨r,⟨hr.1,by linarith⟩,?_,?_,?_⟩
  · rw [swing_near _ hl,reads le_rfl hr.1,sin_add_nat_mul_two_pi,sin_zero,mul_zero,zero_div]
  · rw [drift,reads le_rfl hr.1,sin_add_nat_mul_two_pi,sin_zero,mul_zero,zero_div,ite_self]
  have he (y : ℝ) (hy : y ∈ Ioo 0 r) :
      surplus u =ᶠ[𝓝 y] (fun z => bank u (drift u z,z)-400) := by
    filter_upwards [Ioo_mem_nhds hy.1 (hy.2.trans_le hl)] with z hz
    exact actual_sample u ⟨hz.1,hz.2.le⟩
  have hc : Continuous (fun y => bank u (drift u y,y)-400) :=
    ((smooth u).continuous.comp ((drift_cont u).prodMk continuous_id)).sub continuous_const
  have hm : MonotoneOn (fun y => bank u (drift u y,y)-400) (Icc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc.continuousOn
    · rw [interior_Icc]
      intro y hy
      exact ((hd (show y ∈ Ioo 0 δ from ⟨hy.1,hy.2.trans_le
        (hr.2.trans (min_le_left _ _))⟩)).1.congr_of_eventuallyEq
          (he y hy).symm).differentiableWithinAt
    rw [interior_Icc]
    intro y hy
    rw [← (he y hy).deriv_eq]
    exact (hd (show y ∈ Ioo 0 δ from ⟨hy.1,hy.2.trans_le
      (hr.2.trans (min_le_left _ _))⟩)).2.le
  exact fun x hx y hy hxy => (sub_le_sub_iff_right (400:ℝ)).mp (hm hx hy hxy)

theorem joined (u : ℝ) : ∃ r, Ramble.Join (rule u) (drift u) r := by
  obtain ⟨r,hr,hc,he,hm⟩ := exit_row u
  refine ⟨r,hr,hc,drift_zero u,he,drift_cont u,fun t => ?_,hm⟩
  exact abs_le.mp ((drift_in _ _).trans (by norm_num : (3:ℝ)/16 ≤ 2))

theorem balanced (u : ℝ) : feasible (terrain u) 400 := by
  obtain ⟨_,hr⟩ := joined u
  exact hr.bill

theorem easy (hu : 98 < u) : Thread.optimum (terrain u) := by
  obtain ⟨_,hr⟩ := joined u
  exact hr.chosen fun t => by simp [drift,if_neg hu.not_ge]

end Water.RootRidge
