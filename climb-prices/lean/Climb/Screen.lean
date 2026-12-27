import Climb.Support
import Water.Around
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
namespace Climb


open Water Water.Spiral Water.Wrap
variable {z y w : ℂ} {a b t : ℝ}

theorem retreat {u v : ℝ} (hu : u ∈ strip) (ht : t ∈ Ioo (0:ℝ) 1)
    (hs : 0.95 ≤ t) (hv : |u+t*(v-u)| ≤ 1.75) : v ∈ strip := by
  rw [abs_le] at hv
  constructor
  · by_contra! hn
    nlinarith [hu.2,ht.2,ht.1,hv.1]
  by_contra! hn
  nlinarith [hu.1,ht.2,ht.1,hv.2]

theorem fraction (hz : z ∈ box) (hy : y ∉ box) (ht : t ∈ Ioo (0:ℝ) 1)
    (h₁ : |(Spiral.along z y t).re| ≤ 1.75) (h₂ : |(Spiral.along z y t).im| ≤ 1.75) :
    t < 0.95 := by
  by_contra! hs
  simp only [Spiral.along,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.sub_im,zero_mul,sub_zero,
    add_zero] at h₁ h₂
  exact hy (xy_box.mpr ⟨retreat (xy_box.mp hz).1 ht hs h₁,retreat (xy_box.mp hz).2 ht hs h₂⟩)

def wall (a b : ℝ) (w : ℂ) := max (|w.re|-1.6) (max (a-w.im) (w.im-b))

theorem wall_sub (ha : -1.75 ≤ a) (hb : b ≤ 1.75) (hw : wall a b w ≤ 0) :
    w ∈ box ∧ |w.re| ≤ 1.75 ∧ |w.im| ≤ 1.75 := by
  simp only [wall,max_le_iff,sub_nonpos] at hw
  have hx := abs_le.mp hw.1
  exact ⟨xy_box.mpr ⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,
    ⟨by linarith [hw.2.1],by linarith [hw.2.2]⟩⟩,by linarith [hw.1],
    abs_le.mpr ⟨by linarith [hw.2.1],by linarith [hw.2.2]⟩⟩

theorem wall_cases (hw : wall a b w = 0) :
    |w.re| ≤ 1.6 ∧ w.im ∈ Icc a b ∧ (|w.re| = 1.6 ∨ w.im = a ∨ w.im = b) := by
  have hh := hw.le
  simp only [wall,max_le_iff,sub_nonpos] at hh
  refine ⟨hh.1,hh.2,?_⟩
  by_contra! he
  exact hw.not_lt (max_lt (sub_neg.mpr (lt_of_le_of_ne hh.1 he.1))
    (max_lt (sub_neg.mpr (lt_of_le_of_ne hh.2.1 he.2.1.symm))
      (sub_neg.mpr (lt_of_le_of_ne hh.2.2 he.2.2))))

theorem screen {f g : ℂ → ℝ} (hz : z ∈ box) (hlo : max (f z) (g z) ≤ 789)
    (ha : -1.75 ≤ a) (hb : b ≤ 1.75) (hin : wall a b z < 0)
    (h : ∀ w : ℂ, wall a b w = 0 → f w = g w ∧ 799.78 ≤ f w) :
    Safe box 800 1 f g z := by
  intro y hy
  have he : 0 < wall a b y := lt_of_not_ge fun k => hy (wall_sub ha hb k).1
  have hc : Continuous (fun t : ℝ => wall a b (Spiral.along z y t)) := by
    have hh := along_continuous z y
    unfold wall
    fun_prop
  obtain ⟨t,ht,hw⟩ := intermediate_value_Ioo zero_le_one hc.continuousOn
    (show (0:ℝ) ∈ Ioo (wall a b (Spiral.along z y 0)) (wall a b (Spiral.along z y 1)) by
      simpa only [along_zero,along_one] using And.intro hin he)
  obtain ⟨hm,hr,hi⟩ := wall_sub ha hb hw.le
  have hs := fraction hz hy ht hr hi
  obtain ⟨hk,hu⟩ := h _ hw
  refine ⟨t,ht,hm,hk,?_,?_⟩
  · nlinarith [ht.2]
  have hd := (norm_sub_le (Spiral.along z y t) z).trans (add_le_add (box_bound _ hm) (box_bound _ hz))
  linarith

end Climb
