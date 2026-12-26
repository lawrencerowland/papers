import Detours.Schedule

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour


open Real Ridge
namespace Waves

variable {R : ℝ → ℝ} {δ : ℝ}

theorem slow_schedule (hR : Subpower R) : Slow (frequency (schedule R)) := by
  intro j
  by_cases hj : j = 0
  · subst j
    exact Eventually.of_forall (fun n => by rw [pow_zero,Real.one_le_exp_iff];positivity)
  let q : ℝ := 1/(4*j)
  have hq : 0 < q := by unfold q;positivity
  filter_upwards [sized hR hq,linear_price (12*π) hq,eventually_ge_atTop 1]
    with n ⟨h0,h1,_⟩ h2 hn
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have he : 1 ≤ exp (q*n) := Real.one_le_exp_iff.mpr (by positivity)
  have hm : (schedule R n:ℝ) ≤ 3*n*exp (q*n) := by
    rw [schedule,Nat.cast_add,Nat.cast_one]
    have hh := Nat.floor_le (show 0 ≤ (n:ℝ)*(1 + demand R n) by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)]
  have hh : |frequency (schedule R) n| ≤ exp (q*n+q*n) := by
    rw [frequency,abs_of_nonneg (by positivity),Real.exp_add]
    apply (mul_le_mul_of_nonneg_left hm (show 0 ≤ 4*π by positivity)).trans
    rw [show 4*π*(3*n*exp (q*n))=12*π*n*exp (q*n) by ring]
    exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  apply (pow_le_pow_left₀ (abs_nonneg _) hh j).trans
  rw [← Real.exp_nat_mul]
  have hj' : (j:ℝ) ≠ 0 := by exact_mod_cast hj
  unfold q
  exact le_of_eq (congrArg Real.exp (by field_simp;ring))

def index (δ : ℝ) := ⌊-log δ / 16⌋₊

theorem rising : Tendsto index (𝓝[>] 0) atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_neg_atBot_atTop.comp
    Real.tendsto_log_nhdsGT_zero).atTop_div_const (by norm_num : 0 < (16:ℝ)))

theorem covered (hd : 0 < δ) (h : δ < 1) : δ ∈ window (index δ) := by
  have hi : (index δ:ℝ) ≤ -log δ/16 := Nat.floor_le (by linarith [Real.log_neg hd h])
  have he : -log δ/16 < (index δ:ℝ)+1 := Nat.lt_floor_add_one _
  constructor
  · exact (Real.exp_le_exp.mpr (by linarith : -16*((index δ:ℝ)+1) ≤ log δ)).trans_eq
      (Real.exp_log hd)
  exact (Real.exp_log hd).symm.trans_le (Real.exp_le_exp.mpr (by linarith))

theorem dominates (hR : Subpower R) (C : ℝ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, C * (1+|R δ|) < L (mountain (schedule R)) δ := by
  filter_upwards [rising.eventually (sized hR zero_lt_one),
    rising.eventually (eventually_ge_atTop 32),
    (tendsto_natCast_atTop_atTop.comp rising).eventually (eventually_ge_atTop (8*C)),
    Ioo_mem_nhdsGT zero_lt_one] with δ hs hn hc hd
  have hw := covered hd.1 hd.2
  have h1 : 8*C ≤ (index δ:ℝ) := hc
  have h2 := hs.2.2 _ hw
  apply lt_of_lt_of_le _ (cost_floor (slow_schedule hR) hn (enough R _) hd.1 hw.2)
  rw [lt_div_iff₀ (by norm_num),schedule,Nat.cast_add,Nat.cast_one]
  apply lt_of_le_of_lt _ (Nat.lt_floor_add_one _)
  rw [show C * (1+|R δ|) * 8 = 8*C*(1+|R δ|) by ring]
  exact mul_le_mul h1 (add_le_add le_rfl h2) (by positivity) (Nat.cast_nonneg _)

/-- The reference is selected before the target rate. Even the full
record permits arbitrarily fast subpower growth in this eventual sense. -/
theorem no_ceiling (R : ℝ → ℝ) (hR : Subpower R) :
    ∃ f : Plane → ℝ, Last.same f (Last.hill 0) ∧ Last.alternatives f 1 ∧
      ∀ C : ℝ, ∀ᶠ δ : ℝ in 𝓝[>] 0, C * (1+|R δ|) < L f δ :=
  ⟨mountain (schedule R),reference (built (slow_schedule hR)),
    fixed_outcome (built (slow_schedule hR)) (both_sides (enough R)),dominates hR⟩

end Waves
end Detours
