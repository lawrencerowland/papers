import Water.Queries

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Movie
open Paired Paired.Sard

open Last SixCases LocalView Metric

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


/-! A smooth function supported on the positive side of a coordinate
vanishes faster than any power there, uniformly over a compact set.
Only the mean value inequality and induction are needed. -/

variable {B V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {Φ : B × ℝ → V}

omit [NormedSpace ℝ B] [NormedSpace ℝ V] in
theorem at_edge (hc : Continuous Φ) (hz : ∀ p : B × ℝ, p.2 < 0 → Φ p = 0)
    (b : B) : Φ (b,0) = 0 := by
  have he : EqOn (fun t : ℝ => Φ (b,t)) (fun _ => 0) (Iio 0) := fun _ h => hz _ h
  exact he.closure (hc.comp (continuous_const.prodMk continuous_id)) continuous_const
    (show (0:ℝ) ∈ closure (Iio 0) by simp)

theorem zero_on_open {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : W → V} {U : Set W} (ho : IsOpen U) (hz : ∀ w ∈ U, f w = 0) {p : W}
    (h : p ∈ U) : fderiv ℝ f p = 0 := by
  have he : f =ᶠ[𝓝 p] fun _ => (0:V) := by
    filter_upwards [ho.mem_nhds h] with x hx
    exact hz _ hx
  rw [he.fderiv_eq]
  simp

theorem power (n : ℕ) (hs : ContDiff ℝ ∞ Φ)
    (hz : ∀ p : B × ℝ, p.2 < 0 → Φ p = 0) {K : Set B} (hk : IsCompact K) :
    ∃ C > (0:ℝ), ∀ b ∈ K, ∀ x ∈ Icc (0:ℝ) 1, ‖Φ (b,x)‖ ≤ C*x^n := by
  induction n generalizing V with
  | zero =>
    obtain ⟨C,hC⟩ := (hk.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn
      (f := Φ) hs.continuous.continuousOn
    exact ⟨max 1 C,by positivity,fun b hb x hx => by
      rw [pow_zero,mul_one];exact (hC _ ⟨hb,hx⟩).trans (le_max_right ..)⟩
  | succ n ih =>
    have hd : ContDiff ℝ ∞ (fderiv ℝ Φ) := hs.fderiv_right (by simp)
    have he : ∀ p : B × ℝ, p.2 < 0 → fderiv ℝ Φ p = 0 :=
      fun _ h => zero_on_open (U := {p : B × ℝ | p.2 < 0}) (isOpen_lt continuous_snd continuous_const) hz h
    obtain ⟨C,hC,hl⟩ := ih hd he
    refine ⟨C,hC,fun b hb x hx => ?_⟩
    have hv : Convex ℝ (({b} : Set B) ×ˢ Icc (0:ℝ) x) :=
      (convex_singleton b).prod (convex_Icc _ _)
    have hm : ∀ p ∈ ({b} : Set B) ×ˢ Icc (0:ℝ) x,
        ‖fderiv ℝ Φ p‖ ≤ C*x^n := by
      rintro ⟨b',y⟩ ⟨hb',hy⟩
      obtain rfl : b' = b := hb'
      exact (hl _ hb y ⟨hy.1,hy.2.trans hx.2⟩).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.1 hy.2 _) hC.le)
    have hp := hv.norm_image_sub_le_of_norm_fderiv_le
      (fun p _ => hs.differentiable (by simp) p) hm
      (show (b,(0:ℝ)) ∈ _ from ⟨rfl,le_rfl,hx.1⟩)
      (show (b,x) ∈ _ from ⟨rfl,hx.1,le_rfl⟩)
    rw [at_edge hs.continuous hz,sub_zero] at hp
    simpa only [Prod.mk_sub_mk,sub_self,sub_zero,Prod.norm_mk,norm_zero,Real.norm_eq_abs,
      abs_of_nonneg hx.1,max_eq_right hx.1,pow_succ,mul_assoc] using hp

end Water.Movie
