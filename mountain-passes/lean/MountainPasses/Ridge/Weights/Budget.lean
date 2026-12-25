import MountainPasses.Ridge.Weights.Shares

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

def background (b p : Fin n → ℝ) := base * slope b p

def due (b : Fin n → ℝ) (u : Fin (n+1) → ℝ → ℝ) (p : Fin n → ℝ) (i : Fin (n+1)) (t : ℝ) :=
  π * u i (liftH b p t) * speed b p t

theorem background_sm (b : Fin n → ℝ) : ContDiff ℝ ∞ (background b) :=
  contDiff_const.mul (slope_sm b)

theorem background_pos (hb : Frame b) (hp : p ∈ chamber b) : 0 < background b p :=
  mul_pos base_pos (slope_pos hb hp)

theorem background_lt (hb : Frame b) (hp : p ∈ chamber b) : background b p < 1 :=
  lt_trans (mul_lt_of_lt_one_right base_pos (slope_small hb hp)) (by norm_num [base])

theorem due_pos (hb : Frame b) (hu : Shares u) (hp : p ∈ chamber b)
    (i : Fin (n+1)) (ht : t ∈ Icc (0:ℝ) 1) : 0 < due b u p i t :=
  mul_pos (mul_pos pi_pos (hu.pos i _ (Knot.mem hb hp ht))) (speed_pos hb hp _)

theorem due_cont (hb : Frame b) (hu : Shares u) (hp : p ∈ chamber b)
    (i : Fin (n+1)) : ContinuousOn (due b u p i) (Icc 0 1) :=
  (continuousOn_const.mul ((hu.smooth i).continuousOn.comp (sm b p).continuous.continuousOn
    (fun _ ht => Knot.mem hb hp ht))).mul (speed_cont b p).continuousOn

theorem total_due (hb : Frame b) (hu : Shares u) (hp : p ∈ chamber b)
    (ht : t ∈ Icc (0:ℝ) 1) : ∑ i, due b u p i t = π * speed b p t := by
  unfold due
  rw [← Finset.sum_mul,← Finset.mul_sum,hu.sum _ (Knot.mem hb hp ht),mul_one]

namespace Recipe
variable (r : Recipe m u)

def residual (p : Fin n → ℝ) (i : Fin (n+1)) (t : ℝ) :=
  (due b u p i t - r.d * slope b p * r.ground.den i t) / (r.extra i).den i t

def raw (p : Fin n → ℝ) (z : ℂ) :=
  r.ground.wt z * (r.d * slope b p) +
    ∑ i, (r.extra i).wt z * r.residual p i (m.F z)

def fund (p : Fin n → ℝ) (z : ℂ) := r.raw p z * blend (m.F z)

def pool (p : Fin n → ℝ) (z : ℂ) := (r.fund p z + r.fund p (conj z)) * (1/2)

def coast (p : Fin n → ℝ) (z : ℂ) := background b p * (1-blend (m.F z))

def pay (p : Fin n → ℝ) (z : ℂ) := coast (m := m) p z + r.pool p z

theorem residual_pos (hp : p ∈ chamber b) (i : Fin (n+1)) (ht : t ∈ zone) :
    0 < r.residual p i t := by
  have h := Knot.mem r.frame hp (zone_sub ht)
  apply div_pos _ (r.full _ _ ht)
  apply sub_pos.mpr
  calc
    _ = r.d * r.ground.den i t * slope b p := by ring
    _ < π*u i (liftH b p t) * slope b p :=
      mul_lt_mul_of_pos_right (r.fits _ _ h _ ht) (slope_pos r.frame hp)
    _ ≤ _ := mul_le_mul_of_nonneg_left (speed_ge r.frame hp _)
      (mul_pos pi_pos (r.shares.pos _ _ h)).le

theorem residual_cont (hp : p ∈ chamber b) (i : Fin (n+1)) :
    ContinuousOn (r.residual p i) zone :=
  (((due_cont r.frame r.shares hp i).mono zone_sub).sub
    (continuous_const.mul (r.ground.den_sm i).continuous).continuousOn).div
    ((r.extra i).den_sm i).continuous.continuousOn (fun _ ht => (r.full _ _ ht).ne')

theorem raw_lane (p : Fin n → ℝ) (hz : z ∈ lane i) :
    r.raw p z = r.ground.wt z * (r.d * slope b p) +
      (r.extra i).wt z * r.residual p i (m.F z) := by
  unfold raw
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  intro j _ hji
  have hh : z ∉ lane j := fun hj => hji (ridge_unique hj hz)
  rw [(r.off j z hh).eq_of_nhds,zero_mul]

theorem fund_low (p : Fin n → ℝ) (hz : m.F z ≤ start) : r.fund p z = 0 := by
  rw [fund,blend_zero hz,mul_zero]

theorem coast_nn (hb : Frame b) (hp : p ∈ chamber b) (m : Plan w b) (z : ℂ) :
    0 ≤ coast (m := m) p z :=
  mul_nonneg (background_pos hb hp).le (sub_nonneg.mpr (blend_mem _).2)

theorem pay_low (p : Fin n → ℝ) (hz : m.F z ≤ start) : r.pay p z = background b p := by
  rw [pay,pool,fund_low r p hz,fund_low r p (by rwa [m.even]),coast,blend_zero hz]
  ring

theorem fund_bound (hp : p ∈ chamber b) (hz : start ≤ m.F z) :
    4*r.a*background b p < r.raw p z := by
  have ht : m.F z ∈ zone := ⟨hz,m.top z⟩
  calc
    _ = 4*r.a*base*slope b p := by unfold background;ring
    _ < r.d*r.ground.wt z*slope b p :=
      mul_lt_mul_of_pos_right (r.floor_lt z hz) (slope_pos r.frame hp)
    _ = r.ground.wt z*(r.d * slope b p) := by ring
    _ ≤ _ := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
      mul_nonneg ((r.extra i).nonneg _) (r.residual_pos hp i ht).le)

theorem fund_nn (hp : p ∈ chamber b) (z : ℂ) : 0 ≤ r.fund p z := by
  rcases le_total (m.F z) start with h|h
  · exact (r.fund_low p h).ge
  exact mul_nonneg ((mul_pos (mul_pos (by norm_num) r.width.1)
    (background_pos r.frame hp)).le.trans (r.fund_bound hp h).le) (blend_mem _).1

theorem pool_nn (hp : p ∈ chamber b) (z : ℂ) : 0 ≤ r.pool p z :=
  mul_nonneg (add_nonneg (r.fund_nn hp z) (r.fund_nn hp _)) (by norm_num)

theorem even (p : Fin n → ℝ) (z : ℂ) : r.pay p (conj z) = r.pay p z := by
  simp only [pay,pool,coast,m.even,starRingEnd_self_apply]
  ring

theorem lower (hp : p ∈ chamber b) (z : ℂ) : 4*r.a*background b p < r.pay p z := by
  have hc : 4*r.a*background b p < background b p :=
    mul_lt_of_lt_one_left (background_pos r.frame hp) (by linarith [r.width.2])
  rcases le_or_gt (m.F z) start with h|h
  · rwa [r.pay_low p h]
  have hh : 4*r.a*background b p < (r.raw p z + r.raw p (conj z)) * (1/2) := by
    linarith [r.fund_bound hp h.le,r.fund_bound (z := conj z) hp (by rw [m.even];exact h.le)]
  have h0 : 0 < blend (m.F z) :=
    smoothTransition.pos_of_pos (div_pos (sub_pos.mpr h) (sub_pos.mpr start_lt))
  simp only [pay,pool,fund,coast,m.even]
  linarith [mul_lt_mul_of_pos_right hh h0,
    mul_le_mul_of_nonneg_right hc.le (sub_nonneg.mpr (blend_mem (m.F z)).2)]

theorem pos (hp : p ∈ chamber b) (z : ℂ) : 0 < r.pay p z :=
  lt_trans (mul_pos (mul_pos (by norm_num) r.width.1) (background_pos r.frame hp)) (r.lower hp z)

theorem edge (p : Fin n → ℝ) (hz : 1/2 ≤ ‖z‖) : r.pay p z = background b p :=
  r.pay_low p (le_of_not_ge (fun h => hz.not_gt (m.high_small h)))

end Recipe
end MountainPasses.Ridge
