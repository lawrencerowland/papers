import MountainPasses.Ridge.Model.Disjoint

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal ComplexConjugate
namespace MountainPasses.Ridge

variable {n : ℕ} {i : Fin (n+1)} {j : Fin n} {k l : ℕ} {x y : ℝ} {z : ℂ}
variable {b : Fin n → ℝ}

variable {w : ℝ → ℝ}

/-- Constant data for the reference terrain. No site's height is moved
until after this one model has been constructed. -/
structure Plan (w : ℝ → ℝ) (b : Fin n → ℝ) where
  hw : Modulus w
  finite : osgood w ≠ ⊤
  low : Low b
  r : ℝ
  room : Room b r
  c : ℝ
  fit : Sector.Fits (U w) c

theorem plan_exists (hw : Modulus w) (hf : osgood w ≠ ⊤) (hb : Low b) :
    Nonempty (Plan w b) := by
  obtain ⟨r,hr⟩ := rooms b
  obtain ⟨c,hc⟩ := Sector.fits (U_finite hw hf)
  exact ⟨hw,hf,hb,r,hr,c,hc⟩

namespace Plan
variable (m : Plan w b)

def chart (m : Plan w b) (j : Fin n) : ℂ ≃ₜ ℂ where
  toFun z := m.r⁻¹ • (z-(gap j:ℂ))
  invFun u := (gap j:ℂ) + m.r • u
  left_inv z := by simp only [smul_inv_smul₀ m.room.pos.ne',add_sub_cancel]
  right_inv u := by simp only [add_sub_cancel_left,inv_smul_smul₀ m.room.pos.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def turnAt (m : Plan w b) (j : Fin n) : ℂ ≃ₜ ℂ :=
  ((m.chart j).trans (Sector.rays m.fit)).trans (m.chart j).symm

theorem chart_apply (j : Fin n) (z : ℂ) : m.chart j z = m.r⁻¹ • (z-(gap j:ℂ)) := rfl
theorem chart_sm (j : Fin n) : ContDiff ℝ ∞ (m.chart j) := by
  simp only [show ⇑(m.chart j) = fun z => m.r⁻¹ • (z-(gap j:ℂ)) from rfl]
  fun_prop

theorem chart_norm (j : Fin n) (z : ℂ) :
    ‖m.chart j z‖ = dist z (gap j:ℂ) / m.r := by
  rw [chart_apply,norm_smul,norm_inv,Real.norm_of_nonneg m.room.pos.le,dist_eq_norm,div_eq_inv_mul]

theorem chart_zero (j : Fin n) : m.chart j (gap j) = 0 := by simp [chart_apply]

theorem chart_ne (j : Fin n) (hz : z ≠ gap j) : m.chart j z ≠ 0 := by
  rw [← m.chart_zero j]
  exact (m.chart j).injective.ne hz

theorem turn_apply (j : Fin n) (z : ℂ) :
    m.turnAt j z = (gap j:ℂ) + m.r • Sector.move (U w) m.c (m.chart j z) := rfl

theorem turn_fix (j : Fin n) : m.turnAt j (gap j) = gap j := by
  rw [turn_apply,chart_zero,Sector.move_zero,smul_zero,add_zero]

theorem patch : Patches m.r m.turnAt where
  small := m.room.small
  exterior j z hz := by
    change (m.chart j).symm (Sector.move (U w) m.c (m.chart j z)) = z
    rw [Sector.move_far (by rw [m.chart_norm,le_div_iff₀ m.room.pos]; exact hz),
      Homeomorph.symm_apply_apply]

def warp (m : Plan w b) : ℂ ≃ₜ ℂ := m.patch.glue
def F (m : Plan w b) (z : ℂ) := blank b (m.warp z)
def inner (m : Plan w b) (j : Fin n) (z : ℂ) :=
  b j + (base*m.r^2)*Sector.terrain (U w) m.c (m.chart j z)

theorem warp_local (hz : z ∈ ball (gap j:ℂ) (3*m.r)) : m.warp z = m.turnAt j z :=
  m.patch.same j hz

theorem warp_inside (hz : z ∈ ball (gap j:ℂ) (3*m.r)) :
    m.warp z ∈ ball (gap j:ℂ) (3*m.r) := by
  rw [m.warp_local hz]; exact m.patch.interior j hz

theorem warp_outside (hz : ∀ j : Fin n, 2*m.r ≤ dist z (gap j:ℂ)) : m.warp z = z :=
  m.patch.away hz

theorem warp_far (hz : 1/16 ≤ ‖z‖) : m.warp z = z := by
  apply m.warp_outside
  intro j
  by_contra! he
  exact hz.not_gt (near_small m.room (j := j) (mem_ball.mpr (by linarith [m.room.pos])))

theorem warp_fixed (v : Mark n) : m.warp (mark v) = mark v := by
  rcases v with i|j
  · apply m.warp_outside
    intro j
    have hh := (pin_dist j (.inl i) (by simp)).trans (real_distance _ _)
    exact le_trans (by linarith [m.room.small,m.room.pos] : 2*m.r ≤ dx n) hh
  change m.warp (gap j) = _
  rw [m.warp_local (j := j) (mem_ball_self (by linarith [m.room.pos])),turn_fix]
  rfl

theorem warp_peak (i : Fin (n+1)) : m.warp (peak i) = peak i := m.warp_fixed (.inl i)
theorem warp_gap (j : Fin n) : m.warp (gap j) = gap j := m.warp_fixed (.inr j)

theorem peak_value (i : Fin (n+1)) : m.F (peak i) = 1 := by
  rw [F,m.warp_peak]; exact spine_peak b i

theorem gap_value (j : Fin n) : m.F (gap j) = b j := by
  rw [F,m.warp_gap]; exact spine_gap b j

theorem form (hz : z ∈ ball (gap j:ℂ) (3*m.r)) : m.F z = m.inner j z := by
  rw [F,m.room.localForm j _ (m.warp_inside hz),m.warp_local hz,turn_apply,add_sub_cancel_left,
    inner,← Sector.move_quad m.fit,Sector.quad,Sector.quad,Complex.smul_re,Complex.smul_im,
    smul_eq_mul,smul_eq_mul]
  ring

theorem local_eq (hz : z ∈ ball (gap j:ℂ) (3*m.r)) : m.F =ᶠ[𝓝 z] m.inner j := by
  filter_upwards [isOpen_ball.mem_nhds hz] with u hu
  exact m.form hu

theorem elsewhere (hz : ∀ j : Fin n, 2*m.r < dist z (gap j:ℂ)) :
    m.F =ᶠ[𝓝 z] blank b := by
  have h : ∀ᶠ y in 𝓝 z, ∀ j : Fin n, 2*m.r < dist y (gap j:ℂ) := by
    rw [eventually_all]
    exact fun j => (continuousAt_id.dist continuousAt_const).eventually (lt_mem_nhds (hz j))
  filter_upwards [h] with y hy
  rw [F,m.warp_outside (fun j => (hy j).le)]

theorem cases_at (z : ℂ) :
    (∃ j : Fin n, z ∈ ball (gap j:ℂ) (3*m.r)) ∨ (∀ j : Fin n, 2*m.r < dist z (gap j:ℂ)) := by
  by_cases he : ∃ j : Fin n, z ∈ ball (gap j:ℂ) (3*m.r)
  · exact .inl he
  right
  intro j
  exact lt_of_not_ge (fun ht => he ⟨j,mem_ball.mpr (by linarith [m.room.pos])⟩)

end Plan
end MountainPasses.Ridge
