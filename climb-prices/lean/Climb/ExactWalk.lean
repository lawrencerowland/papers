import Climb.Walks
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
open Water Water.Detour Detours
open Detours.Descent (fits Can fits_iff Account)
namespace Climb.Ring


variable {x y t η u : ℝ} {i b : Bool} {k : ℕ}
variable {s t₀ a d c : ℝ} {T : Trip frame P Q d}

def traced (k : ℕ) (z : ℝ) : Plane := (centre k (long z),z-1)

def mileage (k : ℕ) (z : ℝ) := z + 0.4 * phase k (long z)

theorem cos_cost (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x-y| := by
  rw [Real.cos_sub_cos,abs_mul,abs_mul]
  have h : |Real.sin ((x-y)/2)| ≤ |(x-y)/2| := Real.abs_sin_le_abs
  have h' := mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.abs_sin_le_one ((x+y)/2)) (abs_nonneg (-2:ℝ))) h (abs_nonneg _) (by positivity)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_neg (by norm_num : (-2:ℝ) < 0)] at h'
  linarith

theorem trace_distance (k : ℕ) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) (hst : s ≤ t) :
    span (traced k s) (traced k t) ≤ mileage k t - mileage k s := by
  have hl : phase k (long s) ≤ phase k (long t) :=
    mul_le_mul_of_nonneg_left (mo3 (long_mono hs ht hst)) (by positivity)
  have hh := cos_cost (phase k (long t)) (phase k (long s))
  rw [abs_of_nonneg (sub_nonneg.mpr hl)] at hh
  simp only [span,traced,centre,mileage,sub_sub_sub_cancel_right]
  rw [abs_of_nonpos (sub_nonpos.mpr hst),show
    0.4*(1-Real.cos (phase k (long s))) - 0.4*(1-Real.cos (phase k (long t))) =
      0.4*(Real.cos (phase k (long t))-Real.cos (phase k (long s))) by ring,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.4)]
  linarith

theorem trace_mem (k) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) : traced k z ∈ frame := by
  have hh := centre_range k (long z)
  exact on_frame ⟨by linarith [hh.1],by linarith [hh.2]⟩
    ⟨by linarith [hz.1],by linarith [hz.2]⟩

theorem trace_at (k η i) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    land k η i (traced k z) = high η (mark (-1) 0) (long z) := by
  rw [traced,at_south k η i _ hz.2,fixed_open _ _ _ _ hz]

theorem trace_pass (k)
    (he : Small η) (i) :
    Can (land k η i) (0,-1) (0,0) (1+0.8*π*(k:ℝ)) (400-η*mark (-1) 0) := by
  let f := land k η i ∘ traced k
  have hc : Account f 0 1 (400-η*mark (-1) 0) := by
    refine ⟨fun z => -f z,?_,?_⟩
    · simp only [f,Function.comp_apply,trace_at k η i (by norm_num : (0:ℝ) ∈ Icc 0 1),
        trace_at k η i (by norm_num : (1:ℝ) ∈ Icc 0 1),long_zero,long_one (by norm_num : 1 ≤ |(1:ℝ)|),
        high_top,high_valley]
      linarith
    intro s t ha hab hb
    have hs : s ∈ Icc (0:ℝ) 1 := ⟨ha,hab.trans hb⟩
    have ht : t ∈ Icc (0:ℝ) 1 := ⟨ha.trans hab,hb⟩
    refine ⟨neg_le_neg ?_,by linarith⟩
    simp only [f,Function.comp_apply,trace_at k η i hs,trace_at k η i ht]
    exact (high_anti he (mark_range okN (by norm_num [strip] : (0:ℝ) ∈ strip))).antitoneOn
      (long_range _) (long_range _) (long_mono hs ht hab)
  have hw := Descent.retime (γ := traced k) (v := mileage k) (f := land k η i)
    zero_le_one (fun _ hz => ⟨trace_mem k hz,le_rfl⟩)
    (show ContDiff ℝ ∞ (mileage k) by unfold mileage phase;fun_prop).continuous.continuousOn
    (fun _ hs _ ht hst => trace_distance k hs ht hst) hc
  have h₁ : traced k 0 = (0,-1) := by
    rw [traced,long_zero,centre_before _ (by norm_num),zero_sub]
  have h₂ : traced k 1 = (0,0) := by
    rw [traced,long_one (by norm_num),centre_after _ (by norm_num),sub_self]
  have hm : mileage k 1 - mileage k 0 = 1+0.8*π*(k:ℝ) := by
    rw [mileage,mileage,phase,phase,long_one (by norm_num),long_zero,
      h3 (by norm_num),l3 (by norm_num)]
    ring
  rwa [h₁,h₂,hm] at hw

theorem common_walk (k) (he : Small η) (i) :
    fits (land k η i) (4+0.8*π*(k:ℝ)) 400 := by
  have hh := (((row_cost he k i (show (0:ℝ) ∈ Icc (-1) 0 by norm_num)).join
    (trace_pass k he i)).join (pass_to_north he k i)).join (north_row he k i)
  apply fits_iff.mpr
  convert hh using 1 <;> ring

theorem pass (he : Small η) (k i) : bestPass (land k η i) = 400 :=
  pass_eq (admissible he k i) (valley k η i) (common_walk k he i)

end Climb.Ring
