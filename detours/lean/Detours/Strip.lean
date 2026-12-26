import Detours.Ends
import Detours.Tick

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour


open Real Ridge
namespace Waves

open Water.Last Water.Wrap Water.Spiral
namespace Route

local notation "S" => Real.smoothTransition
variable {δ x y : ℝ} {n : ℕ} {N : Plan}

def cost (y : ℝ) := y + S (128*y-1)/8
def atPt (N : Plan) (n : ℕ) (t : ℝ) :=
  (within n t,centre (line N) (within n t))

theorem formula (N : Plan) (hn : 16 ≤ n) (hx : x ∈ Icc (0:ℝ) 1) :
    centre (line N) (within n x) =
      (1-S (128*within n x-1))*sin (frequency N n * curve x)/8 := by
  have hh := small hn hx
  rw [line,east_dial _ hh.1.ne',phase_at _ (by omega) hx,
    smoothTransition.zero_of_nonpos (by linarith [hh.2] : 2*within n x-1 ≤ 0),zero_add]

theorem outer_end (N : Plan) (hn : 16 ≤ n) : atPt N n 0 = (edge n,0) := by
  rw [atPt,formula _ hn (by norm_num),curve_off (by norm_num [active] : (0:ℝ) ∉ active)]
  simp

theorem inner_end (N : Plan) (hn : 16 ≤ n) : atPt N n 1 = (edge (n+1),0) := by
  rw [atPt,formula _ hn (by norm_num),curve_off (by norm_num [active] : (1:ℝ) ∉ active)]
  simp

theorem follows (N : Plan) (hn : 16 ≤ n) (hd : 0 ≤ δ) (hx : x ∈ Icc (0:ℝ) 1) :
    atPt N n x ∈ high N δ := by
  obtain ⟨hp,hq⟩ := small hn hx
  have hl := on_crest N (show within n x ∈ Icc (0:ℝ) 1 from ⟨hp.le,by linarith⟩) hd
  have he : |centre (line N) (within n x)| ≤ 1/8 :=
    east_small _ (by linarith)
  rwa [core he ⟨hp.le,hq⟩] at hl

theorem speed (N : Plan) (hn : 16 ≤ n) (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) (h : x ≤ y) :
    span (atPt N n y) (atPt N n x) ≤
      (cost (within n x) - frequency N n * tick x/8) -
      (cost (within n y) - frequency N n * tick y/8) := by
  have hi := inward (n := n) (by omega) hx.1 h
  have hv : 0 ≤ frequency N n := by unfold frequency;positivity
  let X := 128*within n x-1
  let Y := 128*within n y-1
  have hh : S Y ≤ S X := smoothTransition.monotone (by unfold X Y;linarith)
  have ha : |1-S X| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (smoothTransition.le_one _))]
    linarith [smoothTransition.nonneg X]
  have hb := product_diff ha (abs_sin_le_one (frequency N n*curve y))
    (1-S Y) (sin (frequency N n*curve x))
  rw [show 1-S Y-(1-S X) = S X-S Y by ring,abs_of_nonneg (sub_nonneg.mpr hh)] at hb
  have hc := sine (frequency N n * curve y) (frequency N n * curve x)
  rw [← mul_sub,abs_mul,abs_of_nonneg hv,abs_sub_comm (curve y)] at hc
  have hl := hc.trans (mul_le_mul_of_nonneg_left (curve_range hy h) hv)
  unfold span atPt
  dsimp only
  rw [formula N hn hx,formula N hn hy,abs_of_nonpos (sub_nonpos.mpr hi),
    ← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 8)]
  unfold cost
  unfold X Y at hb
  linarith

theorem one_strip (N : Plan) (hn : 16 ≤ n) (hd : 0 ≤ δ) :
    Nonempty (Trip (high N δ) (edge (n+1),0) (edge n,0)
      (cost (edge n) - cost (edge (n+1)) + 6*N n)) := by
  let v (z : ℝ) := cost (within n (-z)) - frequency N n * tick (-z)/8
  have hv : ContinuousOn v (Icc (-1:ℝ) 0) := by
    unfold v cost within tick
    fun_prop (disch := intro z hz
                       have ha : 16 ≤ (n:ℝ) := by exact_mod_cast hn
                       exact ne_of_gt (by linarith [hz.2]))
  have hm (z : ℝ) (hz : z ∈ Icc (-1:ℝ) 0) : -z ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith [hz.2],by linarith [hz.1]⟩
  have ht := Water.Detour.clock (γ := fun z => atPt N n (-z)) (by norm_num : (-1:ℝ) ≤ 0)
    (fun z hz => follows N hn hd (hm z hz)) hv
    (fun s hs t ht hh => speed N hn (hm t ht) (hm s hs) (neg_le_neg hh))
  simp only [neg_neg,neg_zero,inner_end N hn,outer_end N hn] at ht
  apply slow ht.some
  have he : tick 0 = -1 := by
    rw [tick,smoothTransition.zero_of_nonpos (by norm_num : 16*(0:ℝ)-3 ≤ 0),
      smoothTransition.one_of_one_le (by norm_num : (1:ℝ) ≤ 13-16*0)];ring
  have he' : tick 1 = 2 := by
    rw [tick,smoothTransition.one_of_one_le (by norm_num : (1:ℝ) ≤ 16*1-3),
      smoothTransition.zero_of_nonpos (by norm_num : 13-16*(1:ℝ) ≤ 0)];ring
  unfold v
  rw [neg_neg,neg_zero,he,he',at_one,at_zero,frequency]
  linarith [mul_le_mul_of_nonneg_right pi_le_four (Nat.cast_nonneg (N n) : 0 ≤ (N n:ℝ))]

end Route
end Waves
end Detours
