import Paired.Moments
import Paired.Camera

/-! The slider in the experiment takes convex combinations of the two
surfaces. The heights of the pass, the exact walking budget and the
unchanged orthographic view are consequences of common witnesses. -/
noncomputable section
open Set Real TwoSummits
namespace Paired

variable {t x y s u a b c d : ℝ}

theorem weight_le (ht : t ∈ Icc (0:ℝ) 1) (h₁ : a ≤ b) (h₂ : c ≤ d) :
    (1-t)*a + t*c ≤ (1-t)*b + t*d :=
  add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left h₂ ht.1)

theorem blend_view (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ strip) :
    IsGreatest ((fun y => blend t (x,y)) '' strip) (profile x) := by
  constructor
  · have pick : ∃ y ∈ strip, ∀ d, height d x y = profile x := by
      rcases le_total 0 x with h|h
      · refine ⟨1,by norm_num [strip],fun d => ?_⟩
        simp only [profile,height,colHeight,abs_of_nonneg h,second_top,right_spine]
        ring
      · refine ⟨-1,by norm_num [strip],fun d => ?_⟩
        simp only [profile,height,colHeight,abs_of_nonpos h,first_top,left_spine]
        ring
    obtain ⟨v,hv,he⟩ := pick
    refine ⟨v,hv,?_⟩
    change (1-t)*height false x v + t*height true x v = profile x
    rw [he,he]
    ring
  rintro _ ⟨v,hv,rfl⟩
  have he (d : Bool) : height d x v ≤ profile x :=
    (skyline d hx).2 ⟨v,hv,rfl⟩
  exact (weight_le ht (he false) (he true)).trans (by linarith)

theorem pass_crossing (ht : t ∈ Icc (0:ℝ) 1) {X Y : ℝ → ℝ} (hw : Walk X Y) :
    ∃ s ∈ times, blend t (X s,Y s) ≤ 710 - 350*t := by
  obtain ⟨s,hs,hy⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) hw.2.1
    (show (0:ℝ) ∈ Icc (Y (-1)) (Y 1) by rw [hw.2.2.2.1,hw.2.2.2.2.2.1]; norm_num)
  have hh (d : Bool) := below_row d (hw.2.2.2.2.2.2 s hs).1 (hw.2.2.2.2.2.2 s hs).2
  refine ⟨s,hs,(weight_le ht (hh false) (hh true)).trans ?_⟩
  rw [hy,pass_level,pass_level]
  norm_num [saddle]
  linarith

theorem blend_floor (ht : t ∈ Icc (0:ℝ) 1) (L : ℝ) :
    (∃ X Y, Walk X Y ∧ ∀ s ∈ times, L ≤ blend t (X s,Y s)) ↔ L ≤ 710 - 350*t := by
  constructor
  · rintro ⟨X,Y,hw,h⟩
    obtain ⟨s,hs,hm⟩ := pass_crossing ht hw
    exact (h s hs).trans hm
  intro h
  refine ⟨spine,id,trail,?_⟩
  intro s hs
  have he (d : Bool) : saddle d ≤ height d (spine s) s := by
    rw [on_spine d (show s ∈ strip from (trail.2.2.2.2.2.2 s hs).2)]
    exact over_pass d hs
  exact h.trans (le_trans (by norm_num [saddle]; linarith)
    (weight_le ht (he false) (he true)))

/-- A convex combination of two traces never needs more than the
same convex combination of their total descent budgets. -/
theorem within_mix {f g : ℝ → ℝ} {P Q : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hf : Within f P) (hg : Within g Q) :
    Within (fun y => (1-t)*f y + t*g y) ((1-t)*P+t*Q) := by
  intro n τ hm ha hb
  refine le_trans ?_ (weight_le ht (hf n τ hm ha hb) (hg n τ hm ha hb))
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  dsimp only
  have h (a b : ℝ) : max ((1-t)*a+t*b) 0 ≤ (1-t)*max a 0 + t*max b 0 := by
    exact max_le (weight_le ht (le_max_left _ _) (le_max_left _ _))
      (by simpa using weight_le ht (le_max_right a 0) (le_max_right b 0))
  convert h (f (τ i)-f (τ (i+1))) (g (τ i)-g (τ (i+1))) using 2
  ring

theorem blend_descent (ht : t ∈ Icc (0:ℝ) 1) (L : ℝ) :
    (∃ X Y, Walk X Y ∧ Within (fun s => blend t (X s,Y s)) L) ↔
    90 + 350*t ≤ L := by
  constructor
  · rintro ⟨X,Y,hw,hb⟩
    obtain ⟨s,hs,hm⟩ := pass_crossing ht hw
    have h := includes_drop hb hs
    rw [hw.2.2.1,hw.2.2.2.1] at h
    have hs' : blend t (-1,-1) = 800 := by
      simp [blend,mix,surface]
      ring
    rw [hs'] at h
    linarith
  intro h
  refine ⟨spine,id,trail,fun n τ hm ha hb =>
    (within_mix ht (trail_budget false) (trail_budget true) n τ hm ha hb).trans ?_⟩
  norm_num [saddle]
  linarith

end Paired
