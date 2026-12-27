import Climb.ExactWalk
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
open Water Water.Detour Detours
open Detours.Descent (fits Can fits_iff Account)
namespace Climb.Ring


variable {x y t η u : ℝ} {i b : Bool} {k : ℕ}
variable {s t₀ a d c : ℝ} {T : Trip frame P Q d}

variable {p m q : ℝ}

def spent (η m v : ℝ) := (12-100*η)*(r1 v)^2 + η*(150-100*m)*r2 v
def returned (η m v : ℝ) := (12-100*η)*(2*r5 v-(r5 v)^2) + η*(150-100*m)*r4 v
def dial (t : ℝ) := r5 (long t)*t
def factor (η q t : ℝ) := 1 - η*q*dial t
def cost (η m t : ℝ) := (1+η)*spent η m (long t) + 13*η*dial t

theorem depth_parts (η m v : ℝ) : depth η m v = spent η m v - returned η m v := by
  unfold depth spent returned
  rcases le_total v 0.4 with h|h
  · rw [l5 h]; ring
  rw [h1 (by linarith : 0.2 ≤ v)]
  ring

theorem spent_mono (he : Small η) (hm : m ∈ Icc (0:ℝ) 1) : Monotone (spent η m) := by
  intro a b h
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (b1 a).1 (mo1 h) 2)
    (by linarith [he.2])) (mul_le_mul_of_nonneg_left (mo2 h)
      (mul_nonneg he.1.le (by linarith [hm.2])))

theorem returned_mono (he : Small η) (hm : m ∈ Icc (0:ℝ) 1) : Monotone (returned η m) := by
  intro a b h
  have hl := mo5 h
  have hh : 2*r5 a-(r5 a)^2 ≤ 2*r5 b-(r5 b)^2 := by
    nlinarith [(b5 a).2,(b5 b).2]
  exact add_le_add (mul_le_mul_of_nonneg_left hh (by linarith [he.2]))
    (mul_le_mul_of_nonneg_left (mo4 h) (mul_nonneg he.1.le (by linarith [hm.2])))

theorem dial_mono (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 0.5) : dial s ≤ dial t := by
  have hl := long_mono (show s ∈ Icc 0 1 from ⟨hs,by linarith⟩) ⟨hs.trans hst,by linarith⟩ hst
  exact mul_le_mul (mo5 hl) hst hs (b5 _).1

theorem factor_range (he : Small η) (hq : |q| ≤ 1) (ht : t ∈ Icc (0:ℝ) 0.5) :
    factor η q t ∈ Icc (0:ℝ) (1+η) := by
  have hl : 0 ≤ dial t := mul_nonneg (b5 _).1 ht.1
  have hu : dial t ≤ 1 := (mul_le_of_le_one_left ht.1 (b5 _).2).trans (by linarith [ht.2])
  have hh : |η*q*dial t| ≤ η := by
    rw [abs_mul,abs_mul,abs_of_pos he.1,abs_of_nonneg hl]
    exact (mul_le_of_le_one_right (mul_nonneg he.1.le (abs_nonneg _)) hu).trans
      (mul_le_of_le_one_right he.1.le hq)
  unfold factor
  constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2,he.2]

theorem charge_step (he : Small η) (hm : m ∈ Icc (0:ℝ) 1) (hq : |q| ≤ 1)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 0.5) :
    cost η m s ≤ cost η m t ∧
    depth η m (long t)*factor η q t - depth η m (long s)*factor η q s ≤
      cost η m t - cost η m s := by
  have hl := long_mono (show s ∈ Icc 0 1 from ⟨hs,by linarith⟩) ⟨hs.trans hst,by linarith⟩ hst
  have hd := dial_mono hs hst ht
  have hu := spent_mono he hm hl
  have hv := returned_mono he hm hl
  have hf := factor_range he hq (show t ∈ Icc 0 0.5 from ⟨hs.trans hst,ht⟩)
  have hD : depth η m (long t)-depth η m (long s) ≤
      spent η m (long t)-spent η m (long s) := by
    rw [depth_parts,depth_parts]
    linarith
  have hF : factor η q t - factor η q s ≤ η*(dial t-dial s) := by
    unfold factor
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_le.mp hq).1 he.1.le)
      (sub_nonneg.mpr hd)]
  have hd' := depth_range he hm (long s)
  have Hd := (mul_le_mul_of_nonneg_right hD hf.1).trans
    (mul_le_mul_of_nonneg_left hf.2 (sub_nonneg.mpr hu))
  have Hf := (mul_le_mul_of_nonneg_left hF hd'.1).trans
    (mul_le_mul_of_nonneg_right (hd'.2.trans (by linarith [he.2] : 12+50*η ≤ 13))
      (mul_nonneg he.1.le (sub_nonneg.mpr hd)))
  unfold cost
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left hu (by linarith [he.1]))
    (mul_le_mul_of_nonneg_left hd (by linarith [he.1])),by linarith⟩

theorem cost_bound (he : Small η) (hm : m ∈ Icc (0:ℝ) 1) :
    cost η m 0.5 - cost η m 0 ≤ 12 + 80*η - 100*η*m := by
  have h₀ : spent η m 0 = 0 := by rw [spent,l1 (by norm_num),l2 (by norm_num)]; ring
  have h₁ : spent η m 0.5 = 12+50*η-100*η*m := by
    rw [spent,h1 (by norm_num),h2 (by norm_num)]
    ring
  have h₂ : spent η m 0.5 ≤ 13 := by
    rw [h₁]
    linarith [he.2,mul_nonneg he.1.le hm.1]
  rw [cost,cost,dial,dial,long_half,long_zero,h₀,h5 le_rfl]
  linarith [mul_le_mul_of_nonneg_left h₂ he.1.le,he.1]

theorem approach (he : Small η) (hm : m ∈ Icc (0:ℝ) 1) (hq : |q| ≤ 1)
    (hp : p ∈ Ico (0:ℝ) 1) {f : ℝ → ℝ}
    (hf : ∀ z ∈ Icc (0:ℝ) 0.5, f z =
      high η p (long z) - depth η m (long z)*factor η q z) :
    Account f 0 0.5 (12 + 90*η - 100*η*m) := by
  refine ⟨fun t => cost η m t - high η p (long t),?_,?_⟩
  · simp only [long_half,long_zero,high_screen,high_top]
    linarith [cost_bound he hm,he.1,mul_nonneg he.1.le hp.1]
  intro s t hs hst ht
  rw [hf s ⟨hs,hst.trans ht⟩,hf t ⟨hs.trans hst,ht⟩]
  have h := (high_anti he hp).antitoneOn (long_range _) (long_range _)
    (long_mono (show s ∈ Icc 0 1 from ⟨hs,by linarith⟩) ⟨hs.trans hst,by linarith⟩ hst)
  obtain ⟨h₁,h₂⟩ := charge_step he hm hq hs hst ht
  constructor <;> linarith

end Climb.Ring
