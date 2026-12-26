import Detours.Gates

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour


open Real Ridge
namespace Waves

/-- One wavelength parameter per interval n ≤ 1/v < n+1, where v = 4y. -/
def cell (v : ℝ) := ⌊v⁻¹⌋₊
def offset (v : ℝ) := v⁻¹ - (cell v : ℝ)
def active := Icc (1/8:ℝ) (7/8)

def curve (t : ℝ) :=
  (t-1/4) * smoothTransition (16*t-3) * smoothTransition (13-16*t)

def angle (a : ℕ → ℝ) (v : ℝ) := a (cell v) * curve (offset v)
def dial (a : ℕ → ℝ) (y : ℝ) := y * angle a (4*y)

def Slow (a : ℕ → ℝ) := ∀ j : ℕ, ∀ᶠ n : ℕ in atTop,
  |a n|^j ≤ exp ((n:ℝ)/2)

theorem curve_smooth : ContDiff ℝ ∞ curve := by unfold curve;fun_prop

theorem curve_off {t : ℝ} (ht : t ∉ active) : curve t = 0 := by
  unfold active at ht
  rw [mem_Icc,not_and_or] at ht
  rcases ht with h|h
  · rw [curve,smoothTransition.zero_of_nonpos (by linarith : 16*t-3 ≤ 0),mul_zero,zero_mul]
  rw [curve,smoothTransition.zero_of_nonpos (by linarith : 13-16*t ≤ 0),mul_zero]

theorem straight {t : ℝ} (ht : t ∈ Icc (1/4:ℝ) (3/4)) : curve t = t-1/4 := by
  rw [curve,smoothTransition.one_of_one_le (by linarith [ht.1] : 1 ≤ 16*t-3),
    smoothTransition.one_of_one_le (by linarith [ht.2] : 1 ≤ 13-16*t),mul_one,mul_one]

variable {v y : ℝ} {a : ℕ → ℝ}

theorem offset_mem (hv : 0 < v) : offset v ∈ Ico (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (Nat.floor_le (inv_pos.mpr hv).le),
   sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)⟩

theorem local_cell (hv : 0 < v) :
    (∀ᶠ u in 𝓝 v, cell u = cell v) ∨ (∀ᶠ u in 𝓝 v, offset u ∉ active) := by
  have hi : ContinuousAt (fun r : ℝ => r⁻¹) v := continuousAt_id.inv₀ hv.ne'
  rcases (offset_mem hv).1.eq_or_lt with he|he
  · right
    have hz : v⁻¹ = (cell v : ℝ) := sub_eq_zero.mp he.symm
    filter_upwards [hi.eventually_mem (Ioo_mem_nhds
      (by linarith : (cell v:ℝ)-1/8 < v⁻¹) (by linarith : v⁻¹ < (cell v:ℝ)+1/8))]
      with u hu
    rintro ⟨hl,hr⟩
    unfold offset at hl hr
    rcases le_or_gt (cell v) (cell u) with h|h
    · linarith [hu.2, Nat.cast_le (α := ℝ) |>.mpr h]
    have h' : (cell u:ℝ)+1 ≤ cell v := by exact_mod_cast h
    linarith [hu.1]
  left
  have hm : v⁻¹ ∈ Ioo (cell v:ℝ) ((cell v:ℝ)+1) :=
    ⟨sub_pos.mp he,Nat.lt_floor_add_one _⟩
  filter_upwards [hi.eventually_mem (isOpen_Ioo.mem_nhds hm)] with u hu
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hu.1.le)).mpr ⟨hu.1.le,hu.2⟩

theorem angle_cont (a : ℕ → ℝ) (hv : 0 < v) : ContinuousAt (angle a) v := by
  rcases local_cell hv with hc|hc
  · have h : ContinuousAt (fun u : ℝ => a (cell v) * curve (u⁻¹-(cell v:ℝ))) v :=
      continuousAt_const.mul (curve_smooth.continuous.continuousAt.comp
        ((continuousAt_id.inv₀ hv.ne').sub continuousAt_const))
    apply h.congr
    filter_upwards [hc] with u hu
    rw [angle,offset,hu]
  apply (continuousAt_const (y := (0:ℝ))).congr
  filter_upwards [hc] with u hu
  rw [angle,curve_off hu,mul_zero]

theorem moving (a : ℕ → ℝ) (hy : 0 < y) :
    ContinuousAt (centre (dial a)) y := by
  have hv := angle_cont a (show 0 < 4*y by positivity)
  have hc : ContinuousAt (dial a) y := continuousAt_id.mul (hv.comp
    (f := fun t : ℝ => 4*t) (by fun_prop))
  unfold centre Water.Last.east
  fun_prop (disch := exact hy.ne')

theorem east_dial (a : ℕ → ℝ) (hy : y ≠ 0) :
    centre (dial a) y = smoothTransition (2*y-1) +
      (1-smoothTransition (128*y-1))*sin (angle a (4*y))/8 := by
  rw [centre,Water.Last.east,dial, mul_comm y, mul_inv_cancel_right₀ hy]

end Waves
end Detours
