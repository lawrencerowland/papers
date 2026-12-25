import MountainPasses.Ridge.Weights.Split

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal ComplexConjugate
namespace MountainPasses.Ridge

variable {n : ℕ} {i : Fin (n+1)} {j : Fin n} {k l : ℕ} {x y : ℝ} {z : ℂ}
variable {b : Fin n → ℝ}

variable {w : ℝ → ℝ}

variable {t : ℝ} {a : ℂ}

variable {u : Fin (n+1)}

variable {G : ℂ → ℝ} {A : Set ℂ} {p q : ℂ → ℝ} {d e : ℝ → ℝ}

namespace Plan
variable (m : Plan w b)

def amplitude (m : Plan w b) := base*m.r^2*m.c
def patchHeight (m : Plan w b) (j : Fin n) (z : ℂ) := b j + m.amplitude*Sector.S (U w) z

theorem amplitude_pos : 0 < m.amplitude :=
  mul_pos (mul_pos base_pos (sq_pos_of_pos m.room.pos)) m.fit.pos

theorem patchHeight_cont (j : Fin n) : Continuous (m.patchHeight j) :=
  continuous_const.add (continuous_const.mul (Sector.S_cont m.fit.scale))

theorem value_in_patch (hz : ‖m.chart j z‖ < 1) : m.F z = m.patchHeight j (m.chart j z) := by
  have ht : z ∈ ball (gap j:ℂ) (3*m.r) := by
    rw [mem_ball]
    rw [m.chart_norm,div_lt_one m.room.pos] at hz
    linarith [m.room.pos]
  rw [m.form ht,inner,Sector.terrain_lo hz.le,patchHeight,amplitude,mul_assoc (base*m.r^2)]

theorem disk_total (j : Fin n) :
    ∃ δ > 0, ∃ D : ℝ, 0 ≤ D ∧ ∀ g : ℝ → ℝ≥0∞, Measurable g →
      (∀ y, δ ≤ dist y (b j) → g y = 0) →
      (∫⁻ z, ENNReal.ofReal (Sector.veil (m.chart j z)) * g (m.patchHeight j (m.chart j z))) =
        ENNReal.ofReal D * ∫⁻ y, g y := by
  obtain ⟨δ,hδ,D,hD,hd⟩ := Sector.raised_density m.fit.scale (b j) m.amplitude_pos
  refine ⟨δ,hδ,m.r^2*D,mul_nonneg (sq_nonneg _) hD,fun g hg ho => ?_⟩
  have hm : Measurable (fun z => ENNReal.ofReal (Sector.veil z) * g (m.patchHeight j z)) :=
    Sector.veil_sm.continuous.measurable.ennreal_ofReal.mul (hg.comp (m.patchHeight_cont j).measurable)
  refine (m.chart_test j _ hm).trans ?_
  rw [ENNReal.ofReal_mul (sq_nonneg m.r),mul_assoc]
  exact congrArg (fun x => ENNReal.ofReal (m.r^2)*x) (hd g hg ho)

theorem disk_lane (j : Fin n) :
    ∃ δ > 0, ∃ D : ℝ, 0 ≤ D ∧ ∀ i : Fin (n+1), ∀ g : ℝ → ℝ≥0∞, Measurable g →
      (∀ y, δ ≤ dist y (b j) → g y = 0) →
      (∫⁻ z in lane i, ENNReal.ofReal (Sector.veil (m.chart j z)) * g (m.F z)) =
        ENNReal.ofReal (cutShare j i * D) * ∫⁻ y, g y := by
  obtain ⟨δ,hδ,D,hD,hd⟩ := m.disk_total j
  refine ⟨δ,hδ,D,hD,fun i g hg ho => ?_⟩
  let v := fun z => ENNReal.ofReal (Sector.veil (m.chart j z)) * g (m.patchHeight j (m.chart j z))
  have hv : Measurable v :=
    (Sector.veil_sm.continuous.measurable.ennreal_ofReal.mul
      (hg.comp (m.patchHeight_cont j).measurable)).comp (m.chart j).continuous.measurable
  have he (z) : v (mirror j z) = v z := by
    simp only [v,mirror_chart,patchHeight,Sector.veil_even,Sector.S_even]
  have hn (z) (hz : v z ≠ 0) : ‖m.chart j z‖ < 1 := by
    by_contra! hh
    simp [v,Sector.veil_off hh] at hz
  rw [ENNReal.ofReal_mul (share_nn j i),mul_assoc,← hd g hg ho,
    ← shares hv m j he hn i]
  apply setLIntegral_congr_fun (lane_open i).measurableSet
  intro z _
  rcases lt_or_ge ‖m.chart j z‖ 1 with h|h
  · simp only [v,m.value_in_patch h]
  simp [v,Sector.veil_off h]

theorem disk_smooth (j : Fin n) (k : ContDiffBump (b j)) :
    ContDiff ℝ ∞ (fun z => Sector.veil (m.chart j z) * k (m.F z)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hv := (Sector.veil_sm.comp (m.chart_sm j)).contDiffAt (x := x)
  by_cases hx : ∀ l : Fin n, x ≠ gap l
  · exact hv.mul (k.contDiff.contDiffAt.comp x (m.smooth hx))
  push_neg at hx
  obtain ⟨l,rfl⟩ := hx
  by_cases hl : l = j
  · subst l
    have hb : m.F (gap j) ∈ ball (b j) k.rIn := by
      rw [m.gap_value];exact mem_ball_self k.rIn_pos
    apply hv.congr_of_eventuallyEq
    filter_upwards [m.cont.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hb)] with y hy
    rw [k.one_of_mem_closedBall (ball_subset_closedBall hy),mul_one,Function.comp_apply]
  have hh : 1 < ‖m.chart j (gap l)‖ := by
    rw [m.chart_norm,lt_div_iff₀ m.room.pos,one_mul]
    linarith [m.room.pos,m.room.small,gap_dist l j hl]
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [(m.chart j).continuous.continuousAt.norm.eventually (lt_mem_nhds hh)] with y hy
  rw [Sector.veil_off (le_of_lt hy),zero_mul]

theorem saddle_sample (j : Fin n) : ∃ k : Sample m.F n, 0 < k.wt (gap j) := by
  obtain ⟨δ,hδ,D,hD,hd⟩ := m.disk_lane j
  have hp : 0 < 1-b j := by linarith [(m.low j).2]
  let k := Window.bump (b j) (lt_min hδ hp)
  let W := fun z => Sector.veil (m.chart j z) * k (m.F z)
  let d := fun i t => (cutShare j i*D)*k t
  have he (i) : Slices m.F (lane i) W (d i) := by
    intro g hg
    let h := fun t => ENNReal.ofReal (k t)*g t
    have hm : Measurable h := k.continuous.measurable.ennreal_ofReal.mul hg
    have hn (t) (ht : δ ≤ dist t (b j)) : h t = 0 := by
      have hu : k.rOut ≤ dist t (b j) := (min_le_left _ _).trans ht
      simp [h,k.zero_of_le_dist hu]
    have hi (t) (ht : t ∉ Iic (1:ℝ)) : h t = 0 := by
      have he : 1 < t := lt_of_not_ge ht
      have hu : k.rOut ≤ dist t (b j) :=
        (min_le_right _ _).trans (by rw [Real.dist_eq];linarith [le_abs_self (t-b j)])
      simp [h,k.zero_of_le_dist hu]
    have ht := hd i h hm hn
    rw [← trim measurableSet_Iic hi] at ht
    simp only [W,d,ENNReal.ofReal_mul (Sector.veil_nn _),
      ENNReal.ofReal_mul (mul_nonneg (share_nn j i) hD)]
    simp only [mul_assoc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ht
  let K : Sample m.F n := ⟨W,d,m.disk_smooth j k,fun _ => mul_nonneg (Sector.veil_nn _) k.nonneg,
    fun _ => contDiff_const.mul k.contDiff,fun _ _ => mul_nonneg (mul_nonneg (share_nn _ _) hD)
      k.nonneg,he⟩
  refine ⟨K,?_⟩
  change 0 < W (gap j)
  simp only [W,m.chart_zero,m.gap_value,Sector.veil_one,
    k.one_of_mem_closedBall (mem_closedBall_self k.rIn_pos.le),one_mul,zero_lt_one]

end Plan
end MountainPasses.Ridge
