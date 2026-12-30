import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

open Set Filter Topology Metric
noncomputable section
namespace Distribution

/-! Entire functions for the individual measured Fourier coefficients.
The smallness test uses exponent m. The growth estimate is on the
complex disc of radius m, before heat damping. -/

/-- Polynomial growth loses to a geometric progression. -/
private theorem gate_exponent (D : ℕ) (hD : 1 < D) (m R : ℕ) :
    ∃ L : ℕ, Even L ∧ R < D^L ∧
      ((D^L:ℕ):ℝ)^m ≤ Real.exp ((5/4:ℝ)^L) := by
  have hD' : 1 < (D:ℝ) := by exact_mod_cast hD
  have hb := (tendsto_pow_atTop_atTop_of_one_lt hD').eventually
    (eventually_gt_atTop (R:ℝ))
  have hv := (tendsto_pow_const_mul_const_pow_of_lt_one 1
    (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num : (4:ℝ)/5 < 1)).const_mul
    ((m:ℝ) * D)
  rw [mul_zero] at hv
  obtain ⟨n,hn⟩ := eventually_atTop.1 (hb.and (hv.eventually (gt_mem_nhds one_pos)))
  let L := n+n
  obtain ⟨hu,ht⟩ := hn L (Nat.le_add_right _ _)
  change (R:ℝ) < (D:ℝ)^L at hu
  refine ⟨L,⟨n,rfl⟩,by exact_mod_cast hu,?_⟩
  change (m:ℝ) * D * ((L:ℝ)^1 * ((4:ℝ)/5)^L) < 1 at ht
  rw [pow_one,show (4:ℝ)/5 = ((5:ℝ)/4)⁻¹ by norm_num,inv_pow,← mul_assoc,
    ← div_eq_mul_inv,div_lt_iff₀ (by positivity),one_mul] at ht
  rw [Nat.cast_pow]
  calc
    _ ≤ (Real.exp (D:ℝ)^L)^m := by
      gcongr
      linarith [Real.add_one_le_exp (D:ℝ)]
    _ = Real.exp ((m:ℝ) * ((L:ℝ) * D)) := by rw [Real.exp_nat_mul,Real.exp_nat_mul]
    _ ≤ _ := Real.exp_le_exp.mpr (by convert ht.le using 1;ring)


/-- A holomorphic test attaining a fixed positive lower bound on [1,2]
in the variable w. Outside (0,4) its contribution is negligible. -/
structure Pulse (w : ℝ → ℝ) (m N : ℕ) (b : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ b
  disc : ∀ z : ℂ, ‖z‖ ≤ m → ‖b z‖ ≤ Real.exp N
  realVal : ∀ t : ℝ, ((b t).re:ℂ) = b t
  unit : ∀ t : ℝ, (b t).re ∈ Icc (0:ℝ) 1
  onBand : ∀ t ∈ Icc (0:ℝ) 1, w t ∈ Icc (1:ℝ) 2 → Real.exp (-1) ≤ (b t).re
  offBand : ∀ t ∈ Icc (0:ℝ) 1, w t ∉ Ioo (0:ℝ) 4 → (b t).re * (N:ℝ)^m ≤ 1

theorem entire_pulse {w : ℝ → ℝ} (hw : Continuous w) (m R : ℕ) :
    ∃ N : ℕ, R < N ∧ ∃ b, Pulse w m N b := by
  obtain ⟨q,hq⟩ := exists_polynomial_near_of_continuousOn 0 1
    (fun t => w t - 3/2) (hw.sub continuous_const).continuousOn (1/4) (by norm_num)
  let Q := q.map Complex.ofRealHom
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) (m:ℝ)).exists_bound_of_continuousOn
    Q.differentiable.continuous.continuousOn
  obtain ⟨D,hD⟩ := exists_nat_gt (max B 1)
  obtain ⟨L,he,hR,hL⟩ := gate_exponent D
    (by exact_mod_cast ((le_max_right B 1).trans_lt hD)) m R
  let b (z : ℂ) := Complex.exp (-(Q.eval z)^L)
  have hb (t : ℝ) : b t = (Real.exp (-(q.eval t)^L) : ℂ) := by
    have heq : Q.eval ↑t = ((q.eval t : ℝ):ℂ) := by
      exact (Polynomial.eval_map (p := q) Complex.ofRealHom (t:ℂ)).trans
        (Polynomial.eval₂_at_apply Complex.ofRealHom t)
    simp only [b,heq,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_pow]
  have hr (t : ℝ) : (b t).re = Real.exp (-(q.eval t)^L) := by
    rw [hb,Complex.ofReal_re]
  refine ⟨_,hR,b,((Q.differentiable.pow L).neg).cexp,?_,?_,?_,?_,?_⟩
  · intro z hz
    rw [show b z = Complex.exp (-(Q.eval z)^L) from rfl, Complex.norm_exp,Nat.cast_pow]
    apply Real.exp_le_exp.mpr
    apply (Complex.re_le_norm _).trans
    rw [norm_neg,norm_pow]
    have hv : ‖Q.eval z‖ ≤ B := hB z (by rwa [mem_closedBall,dist_zero_right])
    exact pow_le_pow_left₀ (norm_nonneg _) (hv.trans ((le_max_left B 1).trans hD.le)) _
  · intro t
    rw [hr,hb]
  · intro t
    rw [hr]
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (he.pow_nonneg _))⟩
  · intro t ht ht'
    rw [hr,Real.exp_le_exp,neg_le_neg_iff,← he.pow_abs]
    have hp := abs_lt.mp (hq t ht)
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr
      ⟨by linarith [ht'.1],by linarith [ht'.2]⟩)
  intro t ht ht'
  have hp := abs_lt.mp (hq t ht)
  have hab : (5:ℝ)/4 ≤ |q.eval t| := by
    by_contra! h
    obtain ⟨h1,h2⟩ := abs_lt.mp h
    exact ht' ⟨by linarith,by linarith⟩
  rw [hr,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
  exact hL.trans (Real.exp_le_exp.mpr ((pow_le_pow_left₀ (by norm_num) hab L).trans_eq
    (he.pow_abs _)))

end Distribution
