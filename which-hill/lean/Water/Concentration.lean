import Water.Kernel

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Scan
open Paired Paired.Sard Paired.Layout

/-! The one-dimensional kernel has mass at least r/8 on the strip,
even at an endpoint. Its normalized second moment is at most 32πr². -/

def weight (a : ℝ) (k : ℕ) := ∫ x in strip, kern a k x
def spread (a : ℝ) (k : ℕ) := ∫ x in strip, (x-a)^2*kern a k x

variable {a r : ℝ}

theorem short_piece (ha : a ∈ strip) (hr : 0 < r) (hu : r ≤ 4) :
    ∃ b : ℝ, Icc b (b+r/2) ⊆ strip ∧ ∀ x ∈ Icc b (b+r/2), |x-a| ≤ r/2 := by
  have hh : -2 ≤ a ∧ a ≤ 2 := ha
  rcases le_total a 0 with h|h
  · exact ⟨a,Icc_subset_Icc ha.1 (by linarith),fun x hx => abs_le.mpr
      ⟨by linarith [hx.1],by linarith [hx.2]⟩⟩
  exact ⟨a-r/2,Icc_subset_Icc (by linarith) (by linarith),
    fun x hx => abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩⟩

theorem weight_lower (ha : a ∈ strip) (k : ℕ) : width k / 8 ≤ weight a k := by
  obtain ⟨hr,hu⟩ := width_bounds k
  obtain ⟨b,hb,hp⟩ := short_piece ha hr hu
  let S := Icc b (b+width k/2)
  have hint : IntegrableOn (kern a k) strip :=
    (kern_cont _ _).continuousOn.integrableOn_compact isCompact_Icc
  have hs : (∫ x in S, (1/4:ℝ)) ≤ ∫ x in S, kern a k x :=
    setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne) (hint.mono_set hb)
      measurableSet_Icc (fun x hx => kernel_peak ha (hb hx) k (hp x hx))
  have hu' : ∫ x in S, kern a k x ≤ weight a k :=
    setIntegral_mono_set hint (Eventually.of_forall (kern_pos a k))
      (Eventually.of_forall fun _ hx => hb hx)
  have h := hs.trans hu'
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc,max_eq_left (by linarith)] at h
  linarith

theorem weight_pos (ha : a ∈ strip) (k : ℕ) : 0 < weight a k :=
  lt_of_lt_of_le (div_pos (width_bounds _).1 (by norm_num)) (weight_lower ha k)

theorem rational_bound (a : ℝ) (hr : 0 < r) :
    (∫ x in strip, 4*r^4/(r^2+(x-a)^2)) ≤ 4*π*r^3 := by
  let F (x : ℝ) := 4*r^3*arctan ((x-a)/r)
  let G (x : ℝ) := 4*r^4/(r^2+(x-a)^2)
  have hd (x : ℝ) : HasDerivAt F (G x) x := by
    have h := ((((hasDerivAt_id' x).sub_const a).div_const r).arctan).const_mul (4*r^3)
    convert h using 1
    unfold G
    field_simp
  have hc : Continuous G := continuous_const.div (by fun_prop) (fun _ => by positivity)
  rw [strip,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show (-2:ℝ) ≤ 2 by norm_num),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hc.intervalIntegrable _ _)]
  unfold F
  have h := sub_le_sub (arctan_lt_pi_div_two ((2-a)/r)).le
    (neg_pi_div_two_lt_arctan ((-2-a)/r)).le
  linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4*r^3)]

theorem spread_bound (ha : a ∈ strip) (k : ℕ) :
    spread a k ≤ 32*π*(width k)^2*weight a k := by
  have hr := (width_bounds k).1
  have hk := kern_cont a k
  have hg : Continuous (fun x : ℝ => 4*(width k)^4/((width k)^2+(x-a)^2)) :=
    continuous_const.div (by fun_prop) (fun _ => by positivity)
  have hf : Continuous (fun x => (x-a)^2*kern a k x) := by fun_prop
  have hl := setIntegral_mono_on
    (hf.continuousOn.integrableOn_compact (μ := volume) (K := strip) isCompact_Icc)
    (hg.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc
    (fun _ hx => kernel_decay ha hx k)
  apply (hl.trans (rational_bound a hr)).trans
  linarith [mul_le_mul_of_nonneg_left (weight_lower ha k)
    (by positivity : 0 ≤ 32*π*(width k)^2)]

end Water.Scan
