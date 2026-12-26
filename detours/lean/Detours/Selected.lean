import Detours.Retain
import Detours.Compare
import Detours.Classify

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Jump

variable {f g : Plane → ℝ} {S : Set ℝ} {μ : Measure ℝ} {K z z' a b C d : ℝ}

/-- The disagreement holds on a whole interval meeting the selected
floors in positive measure. Floors, not clearances, are selected here. -/
def intervalLoss (S : Set ℝ) (f g : Plane → ℝ) (z C : ℝ) :=
  ∃ s t, z < s ∧ s < t ∧ t < 400 ∧ 0 < volume (Ioo s t ∩ S) ∧
    ((∀ w ∈ Ioo s t, C * L g (400-w) < L f (400-w)) ∨
     (∀ w ∈ Ioo s t, C * L f (400-w) < L g (400-w)))

theorem across (hf : Admissible f) (hp : bestPass f = 400)
    (H : Control g K) (he : law g = μ) (hq : bestPass g = 400)
    (hab : a < b) (hz : z ≤ z') (hc : 0 < C) (hi : 2*C*C ≤ K)
    (ha : crosses f a d) (hb : ¬ crosses f b (K*d))
    (hw : bracketed S μ K z' a b) : intervalLoss S f g z C := by
  obtain ⟨s,t,hs,hsa,hbt,ht,hr,h₁,h₂⟩ := hw
  have hg := H.hill
  have h₀ := hz.trans_lt hs
  have hst := hsa.trans (hab.trans hbt)
  have h₃ := hst.trans ht
  have h₄ := hbt.trans ht
  by_cases h : C*d < L g (400-s)
  · refine ⟨s,a,h₀,hsa,hab.trans h₄,h₁,Or.inr ?_⟩
    rintro w ⟨hw,hw'⟩
    have hw₀ := hw'.trans (hab.trans h₄)
    have ha' := (budget_at hf hp hw₀).mp (Water.Detour.lower ha hw'.le)
    have hg' := Waves.Route.monotone_length hg (sub_pos.mpr hw₀)
      (sub_le_sub_left hw.le 400)
    exact (mul_le_mul_of_nonneg_left ha' hc.le).trans_lt (h.trans_le hg')
  have h₅ := (budget_at hg hq ht).mp (hr g H he _ ((budget_at hg hq h₃).mpr le_rfl))
  have h₆ : C * L g (400-t) < L f (400-b) := by
    apply lt_of_le_of_lt _ (lt_of_not_ge (mt (budget_at hf hp h₄).mpr hb))
    calc
      _ ≤ C * (2 * L g (400-s)) := mul_le_mul_of_nonneg_left h₅ hc.le
      _ ≤ C * (2 * (C*d)) := by gcongr;exact le_of_not_gt h
      _ = 2*C*C*d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hi ha.some.nonneg
  refine ⟨b,t,h₀.trans (hsa.trans hab),hbt,ht,h₂,Or.inl ?_⟩
  rintro w ⟨hw,hw'⟩
  have hu := Waves.Route.monotone_length hg (sub_pos.mpr ht)
    (sub_le_sub_left hw'.le 400)
  have hv := Waves.Route.monotone_length hf (sub_pos.mpr (hw'.trans ht))
    (sub_le_sub_left hw.le 400)
  exact (mul_le_mul_of_nonneg_left hu hc.le).trans_lt (h₆.trans_le hv)

theorem misses (ν : ℕ → Measure ℝ) (A : ℕ → Set ℝ) {y : ℕ → ℝ} (hy : Levels y)
    (hf : Admissible f) (hp : bestPass f = 400)
    (hx : ∀ n : ℕ, ∃ d, crosses f (y (2*n+1)) d ∧
      ¬ crosses f (y (2*n+2)) ((n+1:ℝ)*d))
    (hw : ∀ n : ℕ, bracketed (A (Nat.unpair n).1) (ν (Nat.unpair n).1) (n+1:ℝ)
      (400-1/((n:ℝ)+1)) (y (2*n+1)) (y (2*n+2)))
    (i : ℕ) (hg : Admissible g) (hq : bestPass g = 400) (he : law g = ν i)
    (hz : z < 400) (hc : 0 < C) : intervalLoss (A i) f g z C := by
  obtain ⟨K,H⟩ := controlled hg
  obtain ⟨m,hm⟩ := exists_nat_gt (max K (2*C*C))
  obtain ⟨k,hk⟩ := eventually_atTop.1 (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (sub_pos.mpr hz)))
  let n := Nat.pair i (max m k)
  have hn : max m k ≤ n := Nat.right_le_pair ..
  have hb : max K (2*C*C) ≤ (n:ℝ)+1 := hm.le.trans ((Nat.cast_le.mpr
    (le_trans (le_max_left _ _) hn)).trans (le_add_of_nonneg_right zero_le_one))
  have hh := hw n
  rw [show (Nat.unpair n).1 = i by simp [n]] at hh
  have hz' : z ≤ 400-1/((n:ℝ)+1) := by
    have hk' : 1/((n:ℝ)+1) < 400-z := hk n ((le_max_right _ _).trans hn)
    linarith
  obtain ⟨d,hd,ht⟩ := hx n
  exact across hf hp (H.higher (max_le_iff.mp hb).1) he hq
    (hy.rise (show 2*n+1 < 2*n+2 by omega)) hz' hc (max_le_iff.mp hb).2 hd ht hh

end Jump
end Detours
