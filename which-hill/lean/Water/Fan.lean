import Water.Vanishing

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Movie
open Paired Paired.Sard

open Last SixCases LocalView Metric

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


/-! Look at a thin region 0 < x ≤ 2t and let a dial oscillate with
phase 1/t there. Every derivative of the dial costs a power of 1/t.
The height change supplies as many powers of x as are needed. -/

abbrev Domain := ℝ × Plane
abbrev Base := (Plane × ℝ) × Plane
abbrev Lifted := Base × ℝ

def point (p : Domain) : Lifted :=
  ((((sin p.1⁻¹,cos p.1⁻¹),p.2.1/p.1),(p.1,p.2.2)),p.2.1)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Φ : Lifted → V} {p : Domain}

omit [NormedSpace ℝ V] in
def masked (Φ : Lifted → V) : Prop :=
  (∀ w, w.2 < 0 → Φ w = 0) ∧ ∀ w, 2 < w.1.1.2 → Φ w = 0

def scaled (k : ℕ) (Φ : Lifted → V) (p : Domain) :=
  if 0 < p.1 then (p.1⁻¹)^k • Φ (point p) else 0

theorem bound (k : ℕ) (hs : ContDiff ℝ ∞ Φ) (hz : masked Φ) (y : ℝ) :
    ∃ A > (0:ℝ), ∀ p : Domain, p.1 ≤ 1/2 → dist p.2.2 y ≤ 1 →
      ‖scaled k Φ p‖ ≤ A*p.1^2 := by
  let K := (closedBall (0:Plane) 1 ×ˢ Icc (0:ℝ) 2) ×ˢ closedBall ((0:ℝ),y) 1
  have hk : IsCompact K :=
    ((isCompact_closedBall _ _).prod isCompact_Icc).prod (isCompact_closedBall _ _)
  obtain ⟨C,hC,h⟩ := power (k+2) hs hz.1 hk
  refine ⟨C*2^(k+2),by positivity,fun p ht hy => ?_⟩
  rw [scaled]
  split
  next hp =>
    by_cases hh : Φ (point p) = 0
    · rw [hh,smul_zero,norm_zero];positivity
    have hx : 0 ≤ p.2.1 := le_of_not_gt fun h => hh (hz.1 _ h)
    have hr : p.2.1 / p.1 ≤ 2 := le_of_not_gt fun h => hh (hz.2 _ h)
    have hf := (div_le_iff₀ hp).mp hr
    have hb : (point p).1 ∈ K := by
      refine ⟨⟨?_,div_nonneg hx hp.le,hr⟩,?_⟩
      · rw [mem_closedBall,dist_zero_right,Prod.norm_def]
        exact max_le (abs_sin_le_one _) (abs_cos_le_one _)
      change ((p.1,p.2.2) : Plane) ∈ closedBall ((0:ℝ),y) 1
      rw [mem_closedBall,Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hp]
      exact max_le (by linarith) hy
    have ha : ‖Φ (point p)‖ ≤ C*p.2.1^(k+2) := h _ hb _ ⟨hx,by linarith⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left (ha.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hf _) hC.le))
      (by positivity : 0 ≤ (p.1⁻¹)^k)).trans_eq ?_
    rw [mul_pow,pow_add p.1,inv_pow]
    field_simp
  rw [norm_zero]
  positivity

theorem slope_at_zero (k : ℕ) (hs : ContDiff ℝ ∞ Φ) (hz : masked Φ)
    (hp : p.1 = 0) : HasFDerivAt (scaled k Φ) (0 : Domain →L[ℝ] V) p := by
  obtain ⟨A,hA,h⟩ := bound k hs hz p.2.2
  have ht : Tendsto (fun u : Domain => A*‖u-p‖) (𝓝 p) (𝓝 0) := by
    simpa using ((continuous_const (y := A)).mul (continuous_id.sub continuous_const).norm
      (g := fun u : Domain => ‖u-p‖)).tendsto p
  have hf : scaled k Φ p = 0 := by simp [scaled,hp]
  rw [hasFDerivAt_iff_tendsto]
  simp only [hf,sub_zero,ContinuousLinearMap.zero_apply]
  refine Tendsto.squeeze' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [closedBall_mem_nhds p (show (0:ℝ) < 1/2 by norm_num)] with u hu
  have hd := mem_closedBall.mp hu
  rw [Prod.dist_eq,Prod.dist_eq,Real.dist_eq,hp,sub_zero] at hd
  have hu₁ := (max_le_iff.mp hd).1
  have hu₂ := (max_le_iff.mp (max_le_iff.mp hd).2).2
  have hb : |u.1| ≤ ‖u-p‖ := by
    rw [Prod.norm_def,Prod.fst_sub,hp,sub_zero,Real.norm_eq_abs];exact le_max_left .. 
  have he := (h u ((le_abs_self _).trans hu₁) (by linarith)).trans
    (mul_le_mul_of_nonneg_left (show u.1^2 ≤ ‖u-p‖^2 from sq_le_sq.mpr (by rwa [abs_norm])) hA.le)
  rcases eq_or_ne u p with rfl|hu'
  · simp
  refine (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (norm_nonneg _))).trans_eq ?_
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hu')
  field_simp

end Water.Movie
