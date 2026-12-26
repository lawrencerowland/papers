import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Real.Pi.Bounds
import Water.SharpRead

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
namespace Survey
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}

variable {i j h w M : ℝ}

/-! A pair with the same entire last column for any chosen frequency,
after removing exceptional sets coming from the first two observations. -/

def repeats (M : ℝ) := ∀ (D F : Set ℝ), scarce D 0.03602 → scarce F 0.06002 →
  ∀ k ≥ M, ∃ u ∈ zone, u ∉ D ∧ u ∉ F ∧ ∃ v ∈ zone, v ∉ D ∧ v ∉ F ∧
    u ≠ v ∧ Track.wave k u = Track.wave k v

theorem get_repeats : ∃ M ≥ (1000000:ℝ), repeats M := by
  obtain ⟨M,hM,hd⟩ := strong
  refine ⟨M,hM,?_⟩
  intro D F hp hq k hk
  obtain ⟨H,hr,he⟩ := last_arc (hM.trans hk)
  obtain ⟨hm,hs⟩ := reserve hp hq hr
  have hi := short_image (k:=k) diff_subset hm hs (fun u hu =>
    hd k hk u hu.1 (he u hu.1 (fun h => hu.2 (Or.inr h))))
  unfold InjOn at hi
  push_neg at hi
  obtain ⟨u,⟨hu,hn⟩,v,⟨hv,ho⟩,heq,hn'⟩ := hi
  simp only [mem_union,not_or] at hn ho
  exact ⟨u,hu,hn.1.1,hn.1.2,v,hv,ho.1.1,ho.1.2,hn',heq⟩

theorem zero_part (hk : 128 ≤ k) (hu : u ∈ zone)
    (h : 1 ≤ |16*y-Track.wave k u|) : bump (y-location u k⁻¹) = 0 := by
  have ht : unitShift k u = Track.wave k u := fast_site hk (zone_dial hu).1
  rw [← ht,unitShift,← mul_sub,abs_mul,abs_of_pos (show (0:ℝ)<16 by norm_num)] at h
  by_contra hn
  linarith [bump_in hn]

theorem bare_at_any (hk : 128 ≤ k) (hu : u ∈ zone) (hv : v ∈ zone)
    (h : 1 ≤ |16*y-Track.wave k u|) (h' : 1 ≤ |16*y-Track.wave k v|) :
    landscape u (k⁻¹,y) = landscape v (k⁻¹,y) := by
  have ha := (zone_dial hu).1
  have hb := (zone_dial hv).1
  rw [SixCases.right ha,SixCases.right hb,Thread.fibre,Thread.fibre]
  rcases column_choice (Thread.setting u k⁻¹) (Thread.setting v k⁻¹) k⁻¹ y with h₁|h₁
  · exact h₁.1
  rw [h₁.1,h₁.2,raw,raw,Thread.row,Thread.row]
  have h₂ := zero_part hk hu h
  have h₃ := zero_part hk hv h'
  rw [late ha] at h₂
  rw [late hb] at h₃
  rw [h₂,h₃]

theorem same_last {x : ℝ} (hu : u ∈ zone) (hv : v ∈ zone)
    (he : Track.wave x⁻¹ u = Track.wave x⁻¹ v) (y : ℝ) :
    landscape u (x,y) = landscape v (x,y) := by
  have ht : Thread.wave u x = Thread.wave v x := by
    rw [Track.wave,Track.wave] at he
    rw [Thread.wave,Thread.wave,mul_comm u,mul_comm v]
    linarith
  rw [SixCases.right (zone_dial hu).1,SixCases.right (zone_dial hv).1,
    Thread.fibre,Thread.fibre,Thread.setting,Thread.setting,ht]

theorem column_quiet (hk : 1000000 ≤ k) (y : ℝ) :
    ∃ D, scarce D 0.06002 ∧ ∃ w : ℝ, ∀ u ∈ zone, u ∉ D → landscape u (k⁻¹,y) = w := by
  obtain ⟨D,hD,he⟩ := small_arc hk (16*y)
  refine ⟨D,hD,?_⟩
  by_cases h : ∃ v ∈ zone, v ∉ D
  · obtain ⟨v,hv,hv'⟩ := h
    exact ⟨landscape v (k⁻¹,y),fun u hu h' =>
      bare_at_any (by linarith) hu hv (he u hu h') (he v hv hv')⟩
  exact ⟨0,fun u hu h' => (h ⟨u,hu,h'⟩).elim⟩

theorem actual_change (hk : 1000000 ≤ k) :
    (k⁻¹,0) ∈ frame ∧ foot k⁻¹ < reference (k⁻¹,0) ∧
    ∃ D, scarce D 0.03602 ∧ ∀ u ∈ zone, u ∉ D → landscape u (k⁻¹,0) = foot k⁻¹ := by
  have hx : 128 ≤ k := by linarith
  have hz : (k⁻¹,0) ∈ frame := (line_position (d:=(1:ℝ)) (by norm_num)
    (k:=k) (max_lt_iff.mpr ⟨by linarith,by norm_num;linarith⟩)).2
  obtain ⟨D,hD,he⟩ := baseline_arc hk
  refine ⟨hz,?_,D,hD,fun u hu h => ?_⟩
  · have hh : location 99 k⁻¹ = 0 := by
      rw [high_wave (by norm_num) hx,waveAt,Thread.gain,
        smoothTransition.zero_of_nonpos (by norm_num : (99:ℝ)-99 ≤ 0)]
      ring
    have hp : 0 < extra k⁻¹ := extra_pos
      ⟨inv_pos.mpr (by linarith),(inv_lt_comm₀ (by linarith) (by norm_num)).mpr (by norm_num;linarith)⟩
    rw [reference,height_near _ hx (by norm_num),hh,sub_zero]
    exact lt_add_of_pos_right _ (mul_pos hp (Echo.positive_bump (by norm_num)))
  rw [height_near _ hx (by norm_num),zero_part hx hu (by simpa using he u hu h),mul_zero,add_zero]

end Survey
end Water.Track
