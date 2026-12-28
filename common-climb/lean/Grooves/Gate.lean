import Grooves.Latitude
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

namespace Fan
variable (A : Fan) {j i : ℕ} {x y z : ℝ} {u v p q : Plane}

def above (x : ℝ) : Plane := (x,√(1-x^2))
theorem above_unit (hx : |x| ≤ 1) : rho (above x) = 1 := by
  have h : 0 ≤ 1-x^2 := by nlinarith [sq_abs x,abs_nonneg x]
  simp only [above,rho,Real.sq_sqrt h,add_sub_cancel,Real.sqrt_one]

theorem above_self (hu : rho u = 1) (h : 0 ≤ u.2) : above u.1 = u := by
  have he := rho_sq u
  rw [hu] at he
  rw [above,show 1-u.1^2=u.2^2 by linarith,Real.sqrt_sq h]

@[fun_prop] theorem above_cont : Continuous above := by unfold above;fun_prop

theorem above_comp (hj : j < A.J) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (h : A.long j y ^ 2 < A.long j x ^ 2) (hw : A.weight j x ≤ A.weight j y) :
    A.opening j (above x) < A.opening j (above y) := by
  have hh := A.lat_pos hj (above_unit hx) (Real.sqrt_nonneg _)
  have hi := A.lat_pos hj (above_unit hy) (Real.sqrt_nonneg _)
  have hs : A.lat j (above x) < A.lat j (above y) := by
    have hx' := A.unit_id hj (above_unit hx)
    have hy' := A.unit_id hj (above_unit hy)
    change A.long j x ^ 2 + _ = 1 at hx'
    change A.long j y ^ 2 + _ = 1 at hy'
    nlinarith
  exact (mul_lt_mul_of_pos_right hs (A.weight_bounds hj x).1).trans_le
    (mul_le_mul_of_nonneg_left hw hi)

theorem above_incr (hj : j < A.J) (hx : -1 ≤ x) (h : x < y) (hy : y ≤ A.c j) :
    A.opening j (above x) < A.opening j (above y) := by
  have hc := abs_lt.mp (A.centre_bound hj)
  have hl := abs_le.mpr (show -1 ≤ x ∧ x ≤ 1 by constructor <;> linarith)
  have hr := abs_le.mpr (show -1 ≤ y ∧ y ≤ 1 by constructor <;> linarith)
  apply A.above_comp hj hl hr _ (A.weight_left h.le hy)
  have h0 : A.long j y ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (A.den hj hr).le
  nlinarith [A.long_incr hj hl hr h]

theorem above_decr (hj : j < A.J) (hx : A.c j ≤ x) (h : x < y) (hy : y ≤ 1) :
    A.opening j (above y) < A.opening j (above x) := by
  have hc := abs_lt.mp (A.centre_bound hj)
  have hl := abs_le.mpr (show -1 ≤ x ∧ x ≤ 1 by constructor <;> linarith)
  have hr := abs_le.mpr (show -1 ≤ y ∧ y ≤ 1 by constructor <;> linarith)
  apply A.above_comp hj hr hl _ (A.weight_right hj hx h.le)
  have h0 : 0 ≤ A.long j x := div_nonneg (by linarith) (A.den hj hl).le
  nlinarith [A.long_incr hj hl hr h]

/-- The opening has no second local maximum anywhere on the unit circle. -/
theorem opening_max (hj : j < A.J) (hu : rho u = 1)
    (hm : ∀ᶠ v in 𝓝 u, rho v = 1 → A.opening j v ≤ A.opening j u) :
    A.opening j u = 1 := by
  obtain ⟨hx,hy⟩ := abs_le.mp ((rho_x u).trans_eq hu)
  obtain ⟨ha,hb⟩ := abs_lt.mp (A.centre_bound hj)
  rcases le_or_gt 0 u.2 with h|h
  · have he := above_self hu h
    have hm' : ∀ᶠ t in 𝓝 u.1, rho (above t) = 1 → A.opening j (above t) ≤ A.opening j u := by
      have hct : Tendsto above (𝓝 u.1) (𝓝 u) := by
        have hf := above_cont.continuousAt (x:=u.1) |>.tendsto
        rw [he] at hf
        exact hf
      exact hct.eventually hm
    rcases lt_trichotomy u.1 (A.c j) with e|e|e
    · obtain ⟨t,ht,ht',hh⟩ := pick_above e hm'
      have hh' := A.above_incr hj hx ht ht'.le
      rw [he] at hh'
      exact (hh'.not_ge (hh (above_unit (abs_le.mpr ⟨by linarith,by linarith⟩)))).elim
    · rw [e] at he
      rw [← he]; exact A.tip_full hj
    obtain ⟨t,ht,ht',hh⟩ := pick_below e hm'
    have hh' := A.above_decr hj ht.le ht' hy
    rw [he] at hh'
    exact (hh'.not_ge (hh (above_unit (abs_le.mpr ⟨by linarith,by linarith⟩)))).elim
  have hi := rho_sq u
  rw [hu] at hi
  have hxl : -1 < u.1 := by nlinarith
  have hxr : u.1 < 1 := by nlinarith
  have he : reflect (above u.1) = u := by
    rw [show above u.1 = reflect u from above_self ((rho_reflect _).trans hu) (neg_nonneg.mpr h.le)]
    simp [reflect]
  have hc : Continuous (fun x => reflect (above x)) := by unfold reflect;fun_prop
  have hm' : ∀ᶠ t in 𝓝 u.1, A.opening j (above u.1) ≤ A.opening j (above t) := by
    have hm'' : ∀ᶠ t in 𝓝 u.1, rho (reflect (above t)) = 1 →
        A.opening j (reflect (above t)) ≤ A.opening j u := by
      have hct : Tendsto (fun x => reflect (above x)) (𝓝 u.1) (𝓝 u) := by
        have hf := hc.continuousAt (x:=u.1) |>.tendsto
        rw [he] at hf
        exact hf
      exact hct.eventually hm
    filter_upwards [hm'',Ioo_mem_nhds hxl hxr] with t ht ht'
    have ht'' := ht ((rho_reflect _).trans (above_unit (abs_le.mpr ⟨ht'.1.le,ht'.2.le⟩)))
    rw [A.opening_reflect,← he,A.opening_reflect] at ht''
    exact neg_le_neg_iff.mp ht''
  rcases le_total u.1 (A.c j) with h₁|h₁
  · obtain ⟨_,ht,ht',hh⟩ := pick_below hxl hm'
    exact ((A.above_incr hj ht.le ht' h₁).not_ge hh).elim
  obtain ⟨_,ht,ht',hh⟩ := pick_above hxr hm'
  exact ((A.above_decr hj h₁ ht ht'.le).not_ge hh).elim

end Fan

end Sharp
end Grooves
