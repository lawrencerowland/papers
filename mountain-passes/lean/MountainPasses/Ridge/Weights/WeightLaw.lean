import MountainPasses.Ridge.Weights.Ledger

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal ComplexConjugate
namespace MountainPasses.Ridge

variable {n : ℕ} {i : Fin (n+1)} {j : Fin n} {k l : ℕ} {x y : ℝ} {z : ℂ}
variable {b : Fin n → ℝ}

variable {p : Fin n → ℝ}

variable {w : ℝ → ℝ} {t : ℝ} {m : Plan w b}
variable {u : Fin (n+1) → ℝ → ℝ}
open Knot

variable {A : Set ℂ} {B : Finset (Fin (n+1))}

theorem Block.balance (h : Block m x A B) (hb : Frame b) (hu : Shares u)
    (hp : p ∈ chamber b) (ht : t ∈ Icc x 1) :
    π * speed b p t * (1-blend t) + ∑ i ∈ B, payout b u p i t =
      ∑ i ∈ B, due b u p i t := by
  simp_rw [payout_eq ht.2]
  rw [← Finset.sum_mul]
  rcases le_total t stop with hl|hl
  · rw [(h.bottom (ht.1.trans hl)).2,total_due hb hu hp ⟨h.cut.1.trans ht.1,ht.2⟩]
    ring
  simp [blend_one hl]

theorem due_sum (B : Finset (Fin (n+1))) (b p : Fin n → ℝ) (t : ℝ) :
    ∑ i ∈ B, due b u p i t = π * speed b p t * ∑ i ∈ B, u i (liftH b p t) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by unfold due;ring

namespace Recipe
variable (r : Recipe m u)

theorem pay_mass (hp : p ∈ chamber b) (h : Block m x A B)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z in A, ENNReal.ofReal (r.pay p z) * g (m.F z)) =
      ∫⁻ t in Icc x 1, ENNReal.ofReal (∑ i ∈ B, due b u p i t) * g t := by
  have hm := ((coast_sm m).slice hp).continuous.measurable
  have hc := (speed_cont b p)
  have hh : Measurable (fun t => π * speed b p t * (1-blend t)) :=
    (measurable_const.mul hc.measurable).mul (measurable_const.sub blend_sm.continuous.measurable)
  simp only [pay,ENNReal.ofReal_add (coast_nn r.frame hp m _) (r.pool_nn hp _),add_mul]
  rw [lintegral_add_left (f := fun z => ENNReal.ofReal (coast (m := m) p z) * g (m.F z))
      (hm.ennreal_ofReal.mul (hg.comp m.cont.measurable)),
    coast_mass r.frame p h g hg,r.pool_mass hp h g hg,
    ← lintegral_add_left (f := fun t => ENNReal.ofReal (π * speed b p t * (1-blend t)) * g t)
      (hh.ennreal_ofReal.mul hg)]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  rw [← add_mul,← ENNReal.ofReal_add
    (mul_nonneg (mul_pos pi_pos (speed_pos r.frame hp t)).le (sub_nonneg.mpr (blend_mem _).2))
    (Finset.sum_nonneg fun i _ => payout_nn r.frame r.shares hp i t),
    h.balance r.frame r.shares hp ht]

/-- The target identity, with ordinary area on the left multiplied by
the smooth positive weight. No exceptional levels are removed. -/
theorem weighted (hp : p ∈ chamber b) (h : Block m x A B)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z in A, ENNReal.ofReal (r.pay p z) * g (liftH b p (m.F z))) =
      ENNReal.ofReal π * ∫⁻ t in Icc (liftH b p x) 1, ENNReal.ofReal (∑ i ∈ B, u i t) * g t := by
  have he := r.pay_mass hp h (fun t => g (liftH b p t)) (hg.comp (sm b p).continuous.measurable)
  rw [he,← Knot.subst r.frame hp h.cut.2,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t _
  dsimp only
  rw [due_sum,ENNReal.ofReal_mul (mul_pos pi_pos (speed_pos r.frame hp t)).le,
    ENNReal.ofReal_mul pi_pos.le,mul_assoc,mul_assoc]

theorem whole (hp : p ∈ chamber b) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z in disc, ENNReal.ofReal (r.pay p z) * g (liftH b p (m.F z))) =
      ENNReal.ofReal π * ∫⁻ t in Icc (0:ℝ) 1, g t := by
  rw [r.weighted hp (disc_block m) g hg,Knot.zero r.frame]
  congr 1
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  rw [r.shares.sum _ ht,ENNReal.ofReal_one,one_mul]

theorem total (hp : p ∈ chamber b) : (∫ z in disc, r.pay p z) = π := by
  have hh := r.whole hp (fun _ => 1) measurable_const
  simp only [mul_one,setLIntegral_one,Real.volume_Icc,sub_zero,ENNReal.ofReal_one] at hh
  rw [integral_eq_lintegral_of_nonneg_ae (f := r.pay p)
    (Eventually.of_forall fun z => (r.pos hp z).le)
    (r.pay_sm.slice hp).continuous.aestronglyMeasurable,hh,ENNReal.toReal_ofReal pi_pos.le]

theorem normalized : Normalized (chamber b) (fun _ => r.a) (background b) r.pay where
  op := chamber_open b
  sm _ _ := (background_sm b).contDiffAt
  width _ _ := contDiffAt_const
  pos _ hp := background_pos r.frame hp
  small _ _ := r.width
  smooth := rect_smooth r.pay_sm
  even p _ x y := r.even p (xy.symm (x,y))
  edge p _ z hz := by
    apply r.edge
    rcases hz with h|h
    · exact h.trans (Complex.abs_re_le_norm (xy.symm z))
    exact h.trans (Complex.abs_im_le_norm (xy.symm z))
  lower _ hp _ := r.lower hp _
  small_c _ hp := background_lt r.frame hp
  total _ hp := r.total hp

end Recipe
end MountainPasses.Ridge
