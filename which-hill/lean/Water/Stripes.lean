import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Real.Pi.Bounds
import Water.TwinTap

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
namespace Survey
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}

variable {i j h w M : ℝ}

/-! A finite interval count. A gap of fraction f from each period P
removes at most f times the length plus two periods. -/

def zone : Set ℝ := Icc (99.9:ℝ) 100

def cell (k P s u : ℝ) : ℤ := ⌊(k*u-s)/P⌋

def excluded (k P s f : ℝ) : Set ℝ := zone ∩
  ⋃ n ∈ Finset.Icc (cell k P s 99.9) (cell k P s 100),
    Icc ((s+n*P)/k) ((s+n*P+f*P)/k)

theorem safe_remainder (hk : 0 < k) (hP : 0 < a)
    (hu : u ∈ zone) (hs : u ∉ excluded k a b c) :
    ∃ n : ℤ, ∃ z ∈ Icc (c*a) a, k*u = z+b+n*a := by
  let n := cell k a b u
  have hl : cell k a b 99.9 ≤ n := Int.floor_mono
    (div_le_div_of_nonneg_right
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hu.1 hk.le) _) hP.le)
  have hr : n ≤ cell k a b 100 := Int.floor_mono
    (div_le_div_of_nonneg_right
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hu.2 hk.le) _) hP.le)
  have hx : (n:ℝ)*a ≤ k*u-b := (le_div_iff₀ hP).mp (Int.floor_le _)
  have hy : k*u-b < ((n:ℝ)+1)*a := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one _)
  refine ⟨n,k*u-b-n*a,⟨?_,by linarith⟩,by ring⟩
  by_contra! he
  apply hs
  exact ⟨hu,mem_iUnion₂.mpr ⟨n,Finset.mem_Icc.mpr ⟨hl,hr⟩,
    (div_le_iff₀ hk).mpr (by linarith),(le_div_iff₀ hk).mpr (by linarith)⟩⟩

theorem excluded_meas (k P s f : ℝ) : MeasurableSet (excluded k P s f) := by
  apply MeasurableSet.inter measurableSet_Icc
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ => measurableSet_Icc

theorem interval_count (hk : 0 < k) (ha : 0 < a) (b : ℝ) :
    ((Finset.Icc (cell k a b 99.9) (cell k a b 100)).card:ℝ)*a ≤ k/10+2*a := by
  have hi : cell k a b 99.9 ≤ cell k a b 100 := by
    apply Int.floor_mono
    exact div_le_div_of_nonneg_right (by linarith) ha.le
  have hn := Int.toNat_of_nonneg
    (show 0 ≤ cell k a b 100 + 1 - cell k a b 99.9 by omega)
  have ht := congrArg (fun x : ℤ => (x : ℝ)) hn
  push_cast at ht
  rw [Int.card_Icc,ht]
  have hx : (cell k a b 100:ℝ)*a ≤ k*100-b := (le_div_iff₀ ha).mp (Int.floor_le _)
  have hy : k*99.9-b < ((cell k a b 99.9:ℝ)+1)*a :=
    (div_lt_iff₀ ha).mp (Int.lt_floor_add_one _)
  linarith

theorem excluded_bound (hk : 1000000 ≤ k) (ha : a ∈ Ioc (0:ℝ) 8)
    (b : ℝ) (hc : c ∈ Icc (0:ℝ) 1) :
    volume.real (excluded k a b c) ≤ c/10 + 0.00002 := by
  let U := Finset.Icc (cell k a b 99.9) (cell k a b 100)
  let rows := fun n : ℤ => Icc ((b+n*a)/k) ((b+n*a+c*a)/k)
  have hp : 0 < k := by linarith
  have hr := ha.1
  have hq := hc.1
  have hv (n : ℤ) : volume.real (rows n) = c*a/k := by
    unfold rows
    rw [volume_real_Icc,← sub_div,add_sub_cancel_left,max_eq_left (by positivity)]
  have hm : volume.real (excluded k a b c) ≤ volume.real (⋃ n ∈ U, rows n) :=
    measureReal_mono inter_subset_right (by
      apply ne_top_of_le_ne_top _ (measure_biUnion_finset_le U rows)
      exact ENNReal.sum_ne_top.mpr fun _ _ => isCompact_Icc.measure_lt_top.ne)
  have hw := hm.trans (measureReal_biUnion_finset_le U rows)
  simp only [hv,Finset.sum_const,nsmul_eq_mul] at hw
  apply hw.trans
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hp).mpr
  have hj : (U.card:ℝ)*a ≤ k/10+2*a := interval_count hp hr b
  nlinarith [mul_le_mul_of_nonneg_left hj hq,mul_le_mul hc.2 ha.2 hr.le zero_le_one]

end Survey
end Water.Track
