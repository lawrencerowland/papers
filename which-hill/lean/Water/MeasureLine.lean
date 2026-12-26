import Water.Strips

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.LocalView
open Paired Paired.Sard

open Last SixCases
open Thread (finiteAt)
open Together (both)

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


theorem visible_change (x y u v : ℝ) :
    |raw u (y,x) - raw v (y,x)| ≤ |extra x| := by
  have h₁ := bump_bound (y-east u x)
  have h₂ := bump_bound (y-east v x)
  have h : |bump (y-east u x) - bump (y-east v x)| ≤ 1 :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  have ht : |taper y| ≤ 1 := by
    unfold taper
    rw [abs_of_nonneg (smoothTransition.nonneg _)]
    exact smoothTransition.le_one _
  simp only [raw,← mul_sub,add_sub_add_left_eq_sub,abs_mul]
  exact (mul_le_of_le_one_left (by positivity) ht).trans
    (mul_le_of_le_one_right (abs_nonneg _) h)

theorem map_change (p : ℂ) (u v : ℝ) :
    |Wrap.profile3D (Last.hill u) p-Wrap.profile3D (Last.hill v) p| ≤ |extra p.re| := by
  by_cases hh : Wrap.profile3D (Last.hill u) p = Wrap.profile3D (Last.hill v) p
  · rw [hh,sub_self,abs_zero];exact abs_nonneg _
  have ht := (Last.limited hh).1
  rw [small_transfer u ht,small_transfer v ht]
  exact visible_change _ _ _ _

theorem discrepancy (x y u v : ℝ) :
    |landscape u (x,y) - landscape v (x,y)| ≤ |extra x| := by
  obtain ⟨A,ha⟩ := model u
  obtain ⟨B,hb⟩ := model v
  rw [ha,hb,A.fibre,B.fibre]
  exact map_change ⟨x,y⟩ (A.setting x) (B.setting x)

theorem choose_radius (A : Finset ℝ) (hb : 0 < b) :
    ∃ r > (0:ℝ), 2*r < b ∧ ∀ x ∈ A, x ≤ 0 ∨ 2*r < x := by
  induction A using Finset.induction_on generalizing b with
  | empty => exact ⟨b/4,by positivity,by linarith,by simp⟩
  | @insert x A _ ih =>
    rcases le_or_gt x 0 with hx|hx
    · obtain ⟨r,h,ht,ha⟩ := ih hb
      exact ⟨r,h,ht,by simp only [Finset.forall_mem_insert];exact ⟨Or.inl hx,ha⟩⟩
    obtain ⟨r,h,ht,ha⟩ := ih (lt_min hb hx)
    obtain ⟨hl,hr⟩ := lt_min_iff.mp ht
    exact ⟨r,h,hl,by simp only [Finset.forall_mem_insert];exact ⟨Or.inr hr,ha⟩⟩

theorem as_close (A : Finset ℝ) (hd : 0 < d) :
    ∃ r > (0:ℝ), r < d ∧ ∀ u : ℝ,
      (∀ x ∈ A, transect (narrow r u) (landscape 99) x) ∧
      ∀ p, |narrow r u p - landscape 99 p| < d := by
  have hs : Continuous extra := by unfold extra;fun_prop
  obtain ⟨b,hb,hh⟩ := Metric.continuousAt_iff.mp (hs.continuousAt (x := 0)) d hd
  obtain ⟨r,hr,ht,ha⟩ := choose_radius A (lt_min hb hd)
  refine ⟨r,hr,by linarith [(lt_min_iff.mp ht).2],fun u => ⟨fun x hx => ?_,?_⟩⟩
  · exact (ha _ hx).elim (left_view _ _) (right_view hr _)
  rintro ⟨x,y⟩
  rcases le_or_gt (2*r) x with hx|hx
  · rw [narrow,away hr hx,sub_self,abs_zero];exact hd
  refine (discrepancy _ _ _ _).trans_lt ?_
  rcases le_or_gt x 0 with he|he
  · rw [extra_off he,abs_zero];exact hd
  have hk := hh (x := x) (by rw [Real.dist_eq,sub_zero,abs_of_pos he]
                             exact hx.trans (lt_min_iff.mp ht).1)
  rwa [Real.dist_eq,extra_off (le_refl 0),sub_zero] at hk

end Water.LocalView
