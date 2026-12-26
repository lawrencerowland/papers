import Water.Flanks

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Fare
open Paired Paired.Sard

open Last RootRidge FixedFloor
open scoped NNReal

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


/-! If the reduction in the swing is already of order 1/N²,
the remaining climb can go straight. No extra descent is needed. -/

variable {H N V : ℝ}

theorem reverse_row (hv : 0 < V) (hy : y ∈ Ioc 0 (rowV V)) :
    ∃ v ≥ V, rowV v = y := by
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc (f := fun z : ℝ => z^6)
    (inv_pos.mpr hv).le (by fun_prop)
    (show y ∈ Icc ((0:ℝ)^6) (V⁻¹^6) from ⟨by simpa using hy.1.le,hy.2⟩)
  change z^6 = y at he
  have hp : 0 < z := hz.1.lt_of_ne (by intro h;subst z;norm_num at he;linarith [hy.1])
  refine ⟨z⁻¹,?_,by rw [rowV,inv_inv,he]⟩
  simpa using inv_anti₀ hp hz.2

theorem earlier (hx : 0 < x) (hy : 0 < y) (h : rowV x ≤ rowV y) : y ≤ x :=
  (inv_le_inv₀ hx hy).mp ((pow_le_pow_iff_left₀ (inv_pos.mpr hx).le (inv_pos.mpr hy).le
    (by norm_num : 6 ≠ 0)).mp h)

theorem centre_margin (h : ready H) (hn : H ≤ N) (hv : N ≤ v)
    (hm : (H/N)^2 ≤ 1-gain u) : Margin H v (fun _ => gain u) := by
  have hp : 0 < H := by linarith [h.1]
  have hp' := hp.trans_le hn
  refine ⟨by linarith [h.1],hn.trans hv,(gain_bound _).1,?_,differentiableAt_const _,by simp⟩
  have hi := div_le_div_of_nonneg_left hp.le hp' hv
  linarith [pow_le_pow_left₀ (div_nonneg hp.le (hp'.le.trans hv)) hi 2]

theorem centre_ride (hu : 98 ≤ u) (h : ready H) (hn : H ≤ N) (hv : N ≤ V)
    (hm : (H/N)^2 ≤ 1-gain u) :
    Road (bank u) (0,0) (straightPoint (rowV V)) 0 1 := by
  have hv' := h.1.trans (hn.trans hv)
  obtain ⟨hp,hq⟩ := rowV_small hv'
  have hp' : 0 < V := by linarith
  have he (v : ℝ) : traverse u (fun _ => gain u) v = straightPoint (rowV v) := by
    simp [traverse,side,straightPoint]
  have hh (y : ℝ) (hy : y ∈ Icc 0 (rowV V)) : 400 ≤ bank u (straightPoint y) := by
    rcases hy.1.eq_or_lt with hy'|hy'
    · rw [← hy'];exact (origin _).ge
    obtain ⟨v,hv'',rfl⟩ := reverse_row hp' ⟨hy',hy.2⟩
    rw [← he]
    exact fair_dry h hu (centre_margin h hn (hv.trans hv'') hm)
  have hs (y : ℝ) (hy : y ∈ Icc 0 (rowV V)) : straightPoint y ∈ frame ∧
      400 ≤ bank u (straightPoint y) :=
    ⟨⟨⟨by norm_num [straightPoint],by change (-2:ℝ) ≤ y;linarith [hy.1]⟩,
      ⟨by norm_num [straightPoint],by change y ≤ 2;linarith [hy.2]⟩⟩,hh _ hy⟩
  refine Road.larger (climb hp.le hs zero_le_one ?_ ?_) (by linarith)
  · intro x _ y _
    simp [Prod.dist_eq,dist_nonneg]
  intro x hx y hy hxy
  change bank u (straightPoint x) ≤ bank u (straightPoint y)
  rcases hx.1.eq_or_lt with hx'|hx'
  · rw [← hx',show straightPoint 0 = (0,0) by rfl,origin]
    exact hh _ hy
  obtain ⟨r,hr,hr'⟩ := reverse_row hp' ⟨hx',hx.2⟩
  obtain ⟨s,hs,hs'⟩ := reverse_row hp' ⟨hx'.trans_le hxy,hy.2⟩
  rw [← hr',← hs',← he,← he]
  apply fair h hu (a := V) (fun _ h' => centre_margin h hn (hv.trans h') hm) hs hr
  exact earlier (hp'.trans_le hr) (hp'.trans_le hs) (by rwa [hr',hs'])

end Water.Fare
