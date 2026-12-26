import Water.PulseRead

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Compass
open Paired Paired.Sard

open Last SixCases LocalView Movie

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


/-! For the first part of the dial choose the reciprocal of a square,
so that the phase is known. Three special squares tell the two
branches apart without estimating any derivative. -/
open RootRidge (gain bonus gain_one bonus_off bonus_on)

def amplitude (u L : ℝ) := gain u * (1 + bonus u * L⁻¹)/16

variable {L : ℝ}

theorem low_wave (hu : u ≤ 99) (hl : 0 < L) (hk : 128 ≤ L^2) :
    location u (L^2)⁻¹ = amplitude u L * sin L := by
  have hh : (L^2)⁻¹ ≤ 1/128 := by rw [one_div];exact inv_anti₀ (by norm_num) hk
  rw [early hu,RootRidge.swing_near _ hh,RootRidge.phase,sqrt_inv,sqrt_sq hl.le,
    show L⁻¹/(L^2)⁻¹ = L by field_simp,amplitude]
  ring

theorem decreasing (hl : 0 < L) :
    StrictAntiOn (fun u => amplitude u L) (Icc (97:ℝ) 99) := by
  intro u hu v hv h
  unfold amplitude
  apply div_lt_div_of_pos_right _ (by norm_num)
  rcases lt_or_ge u 98 with h₁|h₁
  · rw [gain_one h₁.le,one_mul]
    rcases lt_or_ge v 98 with h₂|h₂
    · rw [gain_one h₂.le,one_mul]
      have hb : bonus v < bonus u :=
        step_strict ⟨by linarith,by linarith [hv.1]⟩ ⟨by linarith,by linarith [hu.1]⟩
          (by linarith)
      exact add_lt_add_left (mul_lt_mul_of_pos_right hb (inv_pos.mpr hl)) 1
    rw [bonus_off h₂,zero_mul,add_zero,mul_one]
    exact (RootRidge.gain_bound v).2.trans_lt (lt_add_of_pos_right _
      (mul_pos (bonus_on h₁) (inv_pos.mpr hl)))
  have h₂ := h₁.trans h.le
  rw [bonus_off h₁,bonus_off h₂,zero_mul,add_zero,mul_one,mul_one]
  exact Fare.gain_strict ⟨h₁,hu.2⟩ ⟨h₂,hv.2⟩ h

theorem nonzero_amp (hu : u < 99) (hl : 0 < L) : 0 < amplitude u L := by
  have ha : 0 < gain u := smoothTransition.pos_of_pos (sub_pos.mpr hu)
  have hb : 0 ≤ bonus u := smoothTransition.nonneg _
  unfold amplitude
  positivity

theorem triple (hu : u < 99) (hl : 0 < L) (hk : 128 ≤ L^2) (hs : sin L = 1) :
    0 < location u (L^2)⁻¹ ∧ location u (4*L^2)⁻¹ = 0 ∧ location u (9*L^2)⁻¹ < 0 := by
  have hc : cos L = 0 := by
    have he := sin_sq_add_cos_sq L
    rw [hs] at he;nlinarith
  rw [show 4*L^2 = (2*L)^2 by ring,show 9*L^2 = (3*L)^2 by ring,
    low_wave hu.le hl hk,low_wave hu.le (show 0 < 2*L by positivity) (by nlinarith),
    low_wave hu.le (show 0 < 3*L by positivity) (by nlinarith),
    sin_two_mul,sin_three_mul,hs,hc]
  have hp := nonzero_amp hu (show 0 < 3*L by positivity)
  refine ⟨by simpa using nonzero_amp hu hl,by ring,?_⟩
  linarith

theorem separate (hu : u < 99) (hv : 99 ≤ v) (hl : 0 < L)
    (hk : 128 ≤ L^2) (hs : sin L = 1)
    (ha : location u (L^2)⁻¹ = location v (L^2)⁻¹)
    (hb : location u (4*L^2)⁻¹ = location v (4*L^2)⁻¹)
    (hc : location u (9*L^2)⁻¹ = location v (9*L^2)⁻¹) : False := by
  obtain ⟨h₁,h₂,h₃⟩ := triple hu hl hk hs
  rw [high_wave hv hk] at ha
  rw [high_wave hv (show 128 ≤ 4*L^2 by linarith)] at hb
  have h := repeat_node (hb.symm.trans h₂) (L^2)
  rw [show L^2+2*(4*L^2) = 9*L^2 by ring] at h
  rw [high_wave hv (show 128 ≤ 9*L^2 by linarith),h] at hc
  linarith

end Water.Compass
