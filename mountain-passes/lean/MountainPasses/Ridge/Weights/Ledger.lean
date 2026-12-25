import MountainPasses.Ridge.Weights.Block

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

theorem slice_cut {P : ℂ → ℝ} {D : ℝ → ℝ} {L : Set ℂ} (h : Slices m.F L P D)
    (x : ℝ) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z in L, (high m.F x).indicator (fun z => ENNReal.ofReal (P z) * g (m.F z)) z) =
    ∫⁻ t in Icc x 1, ENNReal.ofReal (D t) * g t := by
  have hh := h ((Ici x).indicator g) (hg.indicator measurableSet_Ici)
  calc
    _ = ∫⁻ z in L, ENNReal.ofReal (P z) * (Ici x).indicator g (m.F z) := by
      apply lintegral_congr
      intro z
      rw [indicator_mul_right]
      exact congrArg (ENNReal.ofReal (P z) * ·) (indicator_comp_right m.F)
    _ = _ := hh.trans (by
      simp_rw [← indicator_mul_right (Ici x) (fun t => ENNReal.ofReal (D t)) g]
      rw [setLIntegral_indicator measurableSet_Ici,Ici_inter_Iic])

namespace Recipe
variable (r : Recipe m u)

theorem pool_mass (hp : p ∈ chamber b) (h : Block m x A B)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z in A, ENNReal.ofReal (r.pool p z) * g (m.F z)) =
      ∫⁻ t in Icc x 1, ENNReal.ofReal (∑ i ∈ B, payout b u p i t) * g t := by
  have hm := (r.pool_sm.slice hp).continuous.measurable.ennreal_ofReal
  rw [h.split (fun z => ENNReal.ofReal (r.pool p z) * g (m.F z)) (hm.mul (hg.comp m.cont.measurable))]
  simp_rw [fun i => slice_cut (r.pool_slice hp i) x g hg]
  have hn := payout_nn r.frame r.shares hp
  simp_rw [fun t => ENNReal.ofReal_sum_of_nonneg (s := B) (fun i _ => hn i t),
    Finset.sum_mul]
  exact (lintegral_finset_sum B (f := fun i t => ENNReal.ofReal (payout b u p i t) * g t)
    (fun i _ => (payout_meas r.frame r.shares hp i).ennreal_ofReal.mul hg)).symm

def bank (b p : Fin n → ℝ) (t : ℝ) := background b p * (1-blend t)

theorem bank_sm (b p : Fin n → ℝ) : ContDiff ℝ ∞ (bank b p) :=
  contDiff_const.mul (contDiff_const.sub blend_sm)

theorem bank_zero (b p : Fin n → ℝ) (ht : stop ≤ t) : bank b p t = 0 := by
  simp [bank,blend_one ht]

theorem coast_mass (hb : Frame b) (p : Fin n → ℝ) (h : Block m x A B)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z in A, ENNReal.ofReal (coast (m := m) p z) * g (m.F z)) =
      ∫⁻ t in Icc x 1, ENNReal.ofReal (π * speed b p t * (1-blend t)) * g t := by
  let v := fun t => ENNReal.ofReal (bank b p t) * g t
  let k := (Ici x).indicator v
  have hv : Measurable v := (bank_sm b p).continuous.measurable.ennreal_ofReal.mul hg
  have hk : Measurable k := hv.indicator measurableSet_Ici
  have hstop (t : ℝ) (ht : stop ≤ t) : v t = 0 := by simp [v,bank_zero _ _ ht]
  have ke (t) (ht : k t ≠ 0) : x ≤ t ∧ t < stop := by
    have hh : t ∈ Ici x := by
      by_contra hn
      exact ht (indicator_of_notMem hn _)
    exact ⟨hh,lt_of_not_ge fun h' => ht ((indicator_of_mem hh v).trans (hstop _ h'))⟩
  calc
    _ = ∫⁻ z : ℂ, k (base-base*‖z-(0:ℂ)‖^2) := by
      rw [← lintegral_indicator h.closed.measurableSet]
      apply lintegral_congr
      intro z
      rw [sub_zero,show base-base*‖z‖^2 = base*(1-‖z‖^2) by ring]
      change A.indicator (v ∘ m.F) z = k _
      by_cases ha : z ∈ A
      · rw [indicator_of_mem ha,Function.comp_apply]
        by_cases hf : m.F z ≤ stop ∨ base*(1-‖z‖^2) ≤ stop
        · rw [← m.collar hf]
          exact (indicator_of_mem (show m.F z ∈ Ici x from h.sub ha) v).symm
        push_neg at hf
        rw [hstop _ hf.1.le]
        exact (not_ne_iff.mp (fun hn => hf.2.not_ge (ke _ hn).2.le)).symm
      rw [indicator_of_notMem ha]
      symm
      by_contra hn
      have hh := ke _ hn
      have hs := (h.bottom (hh.1.trans hh.2.le)).1
      apply ha
      rw [hs]
      change x ≤ m.F z
      rw [m.collar (Or.inr hh.2.le)];exact hh.1
    _ = ENNReal.ofReal (π/base) * ∫⁻ t in Iic base, k t := quadratic_test _ _ _ hk
    _ = ENNReal.ofReal (π/base) * ∫⁻ t in Icc x 1, k t := by
      congr 1
      apply restrict_congr measurableSet_Iic measurableSet_Icc
      intro t ht
      have hh := ke _ ht
      exact iff_of_true (hh.2.trans stop_lt).le
        ⟨hh.1,(hh.2.trans stop_lt).le.trans (by norm_num [base])⟩
    _ = _ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply setLIntegral_congr_fun measurableSet_Icc
      intro t ht
      dsimp only [k]
      rw [indicator_of_mem (show t ∈ Ici x from ht.1)]
      dsimp only [v]
      rw [← mul_assoc,← ENNReal.ofReal_mul (div_pos pi_pos base_pos).le]
      rcases lt_or_ge t stop with hl|hl
      · rw [speed_low hb p (hl.trans stop_lt),bank,background]
        have he : π/base * (base*slope b p*(1-blend t)) = π*slope b p*(1-blend t) := by
          have := base_pos;field_simp
        rw [he]
      simp [bank_zero _ _ hl,blend_one hl]

end Recipe
end MountainPasses.Ridge
