import Detours.BankRunner

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Bank


open Waves Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

open Water.Thread (step_small step_half)
open Descent (amplitude Y upright)

variable {N : Plan} {y x a c δ : ℝ} {k n : ℕ} {p : Plane}

def close (k : ℕ) (y : ℝ) := y ∈ Ioc (0:ℝ) (1/256) ∧ (k:ℝ)*y ≤ 1

theorem close.small (h : close k y) : y ∈ Ioc (0:ℝ) (1/128) :=
  ⟨h.1.1,by linarith [h.1.2]⟩

theorem close.lower (ha : close k a) (hy : 0 < y) (ht : y ≤ a) : close k y :=
  ⟨⟨hy,ht.trans ha.1.2⟩,(mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans ha.2⟩

theorem shine (N : Plan) (hy : close k y) :
    top (slide k) y (swing N y) = swing N y := by
  rw [small_top _ _ (show y ≤ 1/32 by linarith [hy.1.2]),
    slide,smoothTransition.one_of_one_le (show 1 ≤ (1-(k:ℝ)*y)*(2*k)+1 from
      le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hy.2) (by positivity))),one_mul]

theorem same_swing (N : Plan) (hy : y ≤ 1/256) :
    swing N y = Ridge.centre (Descent.sway (frequency N)) y := by
  rw [swing,displace,Descent.sway_read,
    smoothTransition.zero_of_nonpos (by linarith : 256*y-1 ≤ 0),
    smoothTransition.zero_of_nonpos (by linarith : 128*y-1 ≤ 0),
    smoothTransition.zero_of_nonpos (by linarith : 2*y-1 ≤ 0)]
  ring

theorem must_fit (hy : close k y) (he : δ < 400*S (y/2))
    (hf : 400-δ ≤ plain N (slide k) (x,y)) : |x-swing N y| < 1/16 := by
  have ht : profile (slide k) y (swing N y) x ≠ 0 := by
    intro hz
    rw [right_eq _ _ _ hy.1.1.le,hz,add_zero] at hf
    have hh : foot y < 400-δ := by rw [ground_right hy.1.1.le];linarith
    exact hh.not_ge (hf.trans (mul_le_of_le_one_left
      (foot_nonneg (show y ∈ strip from ⟨by linarith [hy.1.1],by linarith [hy.1.2]⟩))
      (show taper x ≤ 1 from smoothTransition.le_one _)))
  by_cases h : broad (swing N y) x ≠ 0
  · exact broad_in h
  apply inside_width (wmin y (swing N y))
  intro hn
  exact ht (by rw [profile,shine N hy,not_not.mp h,hn];ring)

theorem through (hy : close k (Y p)) (he : δ < 400*S (Y p/2))
    (hf : 400-δ ≤ mapHill N (slide k) p) :
    mapHill N (slide k) p = plain N (slide k) (p.2,Y p) ∧
    |p.2 - swing N (Y p)| < 1/16 := by
  have hh := must_fit (N := N) (x := (wrap.map p).2) hy he hf
  have hx : |(wrap.map p).2| ≤ 3/16 := by
    have hu := swing_bound N (Y p)
    unfold amplitude at hu
    linarith [abs_sub_abs_le_abs_sub (wrap.map p).2 (swing N (Y p))]
  have hu := upright hx ⟨hy.1.1.le,hy.small.2⟩
  have hp : p = (Y p,(wrap.map p).2) := wrap.map.injective hu.symm
  have hp' : p.2 = (wrap.map p).2 := congrArg Prod.snd hp
  rw [hp'];exact ⟨rfl,hh⟩

theorem peak (hy : close k y) (hx : |x| ≤ 9/4096) (he : swing N y = 0) :
    400 + 100*exp (-(4*y)⁻¹) ≤ plain N (slide k) (x,y) := by
  have hb : broad (swing N y) x = 1 := broad_one (by rw [he,sub_zero];linarith)
  rw [upper_row _ ⟨hy.1.1.le,by linarith [hy.1.2]⟩ hb (by linarith)]
  have hc : 1/2 ≤ crown N (slide k) y x := by
    rw [crown,shine N hy,he,wthin _ hy.small.2,narrow,← step_half]
    apply smoothTransition.monotone
    have hh := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hh
    norm_num
    linarith
  have hu := (step_small (show 4*y ∈ Ioc (0:ℝ) (1/2) from
    ⟨by linarith [hy.1.1],by linarith [hy.1.2]⟩)).1
  linarith [smoothTransition.nonneg y,mul_le_mul hu hc (by norm_num) (smoothTransition.nonneg _),
    exp_pos (-(4*y)⁻¹)]

theorem trough (hy : close k y) (hx : |x| ≤ 7/4096) (ha : |swing N y| = amplitude) :
    plain N (slide k) (x,y) ≤ 400+800*exp (-6-(4*y)⁻¹) := by
  have hz : crown N (slide k) y x = 0 := by
    rw [crown,shine N hy,wthin _ hy.small.2,narrow]
    apply smoothTransition.zero_of_nonpos
    have hb := congrArg (fun z : ℝ => z^2) ha
    change |swing N y|^2 = amplitude^2 at hb
    rw [sq_abs] at hb
    have hu : 61/1024 ≤ |x - swing N y| := by
      unfold amplitude at ha
      linarith [abs_sub_abs_le_abs_sub (swing N y) x,abs_sub_comm x (swing N y)]
    have hh := pow_le_pow_left₀ (by norm_num) hu 2
    rw [sq_abs] at hh
    rw [hb]
    unfold amplitude
    linarith
  rw [right_eq _ _ _ hy.1.1.le,taper_full (by linarith : |x| ≤ 8/5),one_mul,profile]
  unfold crown at hz
  rw [hz,mul_zero,add_zero]
  have hh : S y ≤ exp (-6-(4*y)⁻¹) := by
    apply (step_small (show y ∈ Ioc (0:ℝ) (1/2) from ⟨hy.1.1,by linarith [hy.1.2]⟩)).2.trans
    rw [exp_le_exp]
    have hp := hy.1.1
    field_simp;linarith [hy.1.2]
  apply (add_le_add le_rfl (mul_le_of_le_one_right (base_nn y)
    (show broad (swing N y) x ≤ 1 from smoothTransition.le_one _))).trans
  rw [shelf ⟨hy.1.1.le,by linarith [hy.1.2]⟩]
  linarith [exp_pos (-6-(4*y)⁻¹)]

end Bank
end Detours
