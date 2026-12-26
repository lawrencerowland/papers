import Water.Recovery

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Scan
open Paired Paired.Sard Paired.Layout

/-! Finite data with a fixed gradient budget. Kernel estimates do not
use a minimum angle between directions. The observations must be exact.
Plane has the product (max) norm, inducing the corresponding dual norm. -/

def Slope (L : ℝ) (f : Plane → ℝ) := ∀ x ∈ frame, ∀ y ∈ frame,
  ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y

variable {f g : Plane → ℝ} {L : ℝ} {z : Plane} {P : Finset ℝ} {k : ℕ}

theorem sub_slope (hf : Admissible f) (hg : Admissible g)
    (hf' : Slope L f) (hg' : Slope L g) : Slope (2*L) (f-g) := by
  intro x hx y hy
  have h₁ := hf.smooth.differentiable (by simp)
  have h₂ := hg.smooth.differentiable (by simp)
  rw [fderiv_sub (h₁ x) (h₂ x),fderiv_sub (h₁ y) (h₂ y),sub_sub_sub_comm]
  apply (norm_sub_le _ _).trans
  linarith [hf' x hx y hy,hg' x hx y hy]

theorem quadratic_peak (hf : Differentiable ℝ f) (hL : 0 ≤ L) (hs : Slope L f)
    (hz : z ∈ frame) (hd : fderiv ℝ f z = 0) (w : Plane) (hw : w ∈ frame) :
    f z - 0 ≤ f w + L * sqdist z w := by
  have hc : Convex ℝ frame := by
    rw [← square_eq]; exact (convex_Icc _ _).prod (convex_Icc _ _)
  let S := frame ∩ Metric.closedBall z (dist w z)
  have hc' : Convex ℝ S := hc.inter (convex_closedBall _ _)
  have hbound (x : Plane) (hx : x ∈ S) : ‖fderiv ℝ f x‖ ≤ L * dist w z := by
    have hh := hs x hx.1 z hz
    rw [hd,sub_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hx.2) hL)
  have h := hc'.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hf x) hbound
    ⟨hz,Metric.mem_closedBall_self dist_nonneg⟩ ⟨hw,Metric.mem_closedBall.mpr le_rfl⟩
  rw [Real.norm_eq_abs,← dist_eq_norm,abs_le] at h
  linarith [mul_le_mul_of_nonneg_left (dist_sq_le z w) hL]

theorem one_sided (hf : Admissible f) (hg : Admissible g)
    (hl : 0 ≤ L) (hf' : Slope L f) (hg' : Slope L g)
    (he : ∀ p ∈ P, ∀ b, total f p b = total g p b)
    (hk : 16*(2^k-1) < P.card) (z : Plane) (hz : z ∈ frame) :
    f z - g z ≤ 128*π*L*(width k)^2 := by
  let F := f-g
  have hc : Continuous F := hf.smooth.continuous.sub hg.smooth.continuous
  obtain ⟨w,hw,hm⟩ := frame_compact.exists_isMaxOn ⟨z,hz⟩ hc.continuousOn
  apply (show f z - g z ≤ F w from hm hz).trans
  by_cases hi : w ∈ Paired.Sard.inner
  · have hd : fderiv ℝ F w = 0 := (hm.localize.isLocalMax
      (mem_of_superset (inner_open.mem_nhds hi) inner_sub)).fderiv_eq_zero
    have hdf : Differentiable ℝ F :=
      (hf.smooth.differentiable (by simp)).sub (hg.smooth.differentiable (by simp))
    have hu := quadratic_peak hdf (by positivity : 0 ≤ 2*L) (sub_slope hf hg hf' hg') hw hd
    have hb := read_window hf.smooth.continuous hg.smooth.continuous (k := k)
      (fun _ _ h => finite_moment hf.smooth.continuous hg.smooth.continuous he
        (h.trans_lt hk)) w
    have hx := weighted_bound hc hw (by positivity) hu hb
    change f w - g w ≤ _
    change f w - g w ≤ _ at hx
    linarith
  rw [show F w = f w - g w from rfl,hf.rim _ hw hi,hg.rim _ hw hi,sub_zero]
  positivity

theorem dyadic (hf : Admissible f) (hg : Admissible g)
    (hl : 0 ≤ L) (hf' : Slope L f) (hg' : Slope L g)
    (he : ∀ p ∈ P, ∀ b, total f p b = total g p b)
    (hk : 16*(2^k-1) < P.card) (z : Plane) (hz : z ∈ frame) :
    |f z - g z| ≤ 128*π*L*(width k)^2 := by
  rw [abs_le]
  have h := one_sided hg hf hl hg' hf' (P := P) (fun p hp b => (he p hp b).symm) hk z hz
  exact ⟨by linarith,one_sided hf hg hl hf' hg' he hk z hz⟩

theorem choose_width {m : ℕ} (hm : 0 < m) :
    ∃ k : ℕ, 16*(2^k-1) < m ∧ width k * m ≤ 128 := by
  obtain ⟨k,h1,h2⟩ := exists_nat_pow_near
    (show (1:ℕ) ≤ (m+15)/16 by omega) (by decide : (1:ℕ)<2)
  rw [pow_succ] at h2
  refine ⟨k,by omega,?_⟩
  have hh : (m:ℝ) ≤ 32*2^k := by exact_mod_cast (show m ≤ 32*2^k by omega)
  rw [width,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

/-- Uniform recovery error from m distinct sets of line totals.
The explicit constant is generous. No angular spacing is assumed. -/
theorem finite_recovery (hf : Admissible f) (hg : Admissible g)
    (hl : 0 ≤ L) (hf' : Slope L f) (hg' : Slope L g)
    (hp : P.Nonempty) (he : ∀ p ∈ P, ∀ b, total f p b = total g p b) :
    (∀ z ∈ frame, |f z - g z| ≤ 2097152*π*L/(P.card:ℝ)^2) ∧
    |bestPass f - bestPass g| ≤ 2097152*π*L/(P.card:ℝ)^2 := by
  have hm := Finset.card_pos.mpr hp
  obtain ⟨k,hk,hr⟩ := choose_width hm
  suffices hh : ∀ z ∈ frame, |f z - g z| ≤ 2097152*π*L/(P.card:ℝ)^2 from
    ⟨hh,stable hf hg hh⟩
  intro z hz
  apply (dyadic hf hg hl hf' hg' he hk z hz).trans
  rw [le_div_iff₀ (by positivity)]
  have h := pow_le_pow_left₀
    (mul_nonneg (width_bounds k).1.le (Nat.cast_nonneg _)) hr 2
  linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 128*π*L)]

end Water.Scan
