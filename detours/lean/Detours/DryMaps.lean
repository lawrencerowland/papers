import Detours.Indistinguishable

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal symmDiff
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Readings

open Waves Collection

/- Each observation has an absolute height and an allowed area of
disagreement. Several precisions at the same height are permitted. -/
def accurate (M : Set (ℝ × ℝ≥0)) (s : ℝ) :=
  ∀ r > (0:ℝ), ∃ m ∈ M, |m.1-s| < r ∧ (m.2:ℝ) < r

def fits (M : Set (ℝ × ℝ≥0)) (f g : Plane → ℝ) :=
  ∀ m ∈ M, volume (Water.Detour.dry f m.1 ∆ Water.Detour.dry g m.1) ≤ ENNReal.ofReal (m.2:ℝ)

variable {f g : Plane → ℝ} {M : Set (ℝ × ℝ≥0)} {p : Plane} {s : ℝ}

theorem fits.flip (H : fits M f g) : fits M g f := by
  intro m hm
  rw [symmDiff_comm]
  exact H m hm

/-- A genuine mismatch can be made strict on both sides of the level.
This uses the exclusion of other local maxima, including weak ones. -/
theorem strict_point (hf : Admissible f) (hg : Continuous g) (hs : s < 800)
    (hp : p ∈ Water.Detour.dry f s) (hq : p ∉ Water.Detour.dry g s) :
    ∃ q ∈ frame, s < f q ∧ g q < s := by
  have hx : g p < s := lt_of_not_ge fun h => hq ⟨hp.1,h⟩
  rcases hp.2.eq_or_lt with he|hl
  · have hnot : ¬ ∀ᶠ q in 𝓝[frame] p, f q ≤ f p := by
      intro h
      rcases (hf.maxima p hp.1).mp h with hP|hP
      · rw [hP,hf.left] at he
        exact hs.ne he
      · rw [hP,hf.right] at he
        exact hs.ne he
    have hw : ∀ᶠ q in 𝓝[frame] p, g q < s :=
      (hg.continuousAt.tendsto.eventually (gt_mem_nhds hx)).filter_mono nhdsWithin_le_nhds
    obtain ⟨q,hq',hr,hw'⟩ := ((not_eventually.mp hnot).and_eventually
      ((eventually_mem_set.mpr self_mem_nhdsWithin).and hw)).exists
    exact ⟨q,hr,he.trans_lt (lt_of_not_ge hq'),hw'⟩
  exact ⟨p,hp.1,hl,hx⟩

theorem fixed_patch (hf : Admissible f) (hg : Continuous g) (hs : 0 < s)
    (hp : p ∈ frame) (hf' : s < f p) (hg' : g p < s) :
    ∃ r > (0:ℝ), ∃ w > (0:ℝ), ∀ a : ℝ, |a-s| < w →
      ball p r ⊆ Water.Detour.dry f a ∆ Water.Detour.dry g a := by
  have hi : p ∈ Sard.inner := by
    by_contra h
    exact (hs.trans hf').ne (hf.rim p hp h).symm
  let w := min ((f p-s)/2) ((s-g p)/2)
  have hw : 0 < w := lt_min (by linarith) (by linarith)
  have hf₁ : s+w < f p := by linarith [show w ≤ (f p-s)/2 from min_le_left _ _]
  have hg₁ : g p < s-w := by linarith [show w ≤ (s-g p)/2 from min_le_right _ _]
  have hu : ∀ᶠ q in 𝓝 p, q ∈ Sard.inner ∧ s+w < f q ∧ g q < s-w :=
    (eventually_mem_set.mpr (inner_open.mem_nhds hi)).and
      ((hf.smooth.continuous.continuousAt.tendsto.eventually (lt_mem_nhds hf₁)).and
      (hg.continuousAt.tendsto.eventually (gt_mem_nhds hg₁)))
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨r,hr,w,hw,?_⟩
  intro a ha q hq
  obtain ⟨h₀,h₁,h₂⟩ := hh hq
  rw [abs_lt] at ha
  exact Set.mem_symmDiff.mpr (Or.inl ⟨⟨inner_sub h₀,by linarith⟩,fun h => by linarith [h.2]⟩)

theorem map_subset (hf : Admissible f) (hg : Admissible g) (hs : s ∈ Ioo (0:ℝ) 800)
    (ha : accurate M s) (hm : fits M f g) : Water.Detour.dry f s ⊆ Water.Detour.dry g s := by
  intro p hp
  by_contra h
  obtain ⟨q,hq,h₁,h₂⟩ := strict_point hf hg.smooth.continuous hs.2 hp h
  obtain ⟨r,hr,w,hw,hu⟩ := fixed_patch hf hg.smooth.continuous hs.1 hq h₁ h₂
  have hb : 0 < 4*r^2 := by positivity
  obtain ⟨m,hmm,hl,hd⟩ := ha (min w (4*r^2)) (lt_min hw hb)
  have hc := (measure_mono (μ:=volume) (hu _ (lt_min_iff.mp hl).1)).trans (hm _ hmm)
  have ht : ENNReal.ofReal (4*r^2) ≤ volume (ball q r) := by
    rw [← Jump.square_area q hr,measureReal_def]
    exact ENNReal.ofReal_toReal_le
  exact (not_lt_of_ge (ht.trans hc)) ((ENNReal.ofReal_lt_ofReal_iff hb).mpr (lt_min_iff.mp hd).2)

theorem recover (hf : Admissible f) (hg : Admissible g) (hs : s ∈ Ioo (0:ℝ) 800)
    (ha : accurate M s) (hm : fits M f g) :
    Water.Detour.dry f s = Water.Detour.dry g s :=
  Subset.antisymm (map_subset hf hg hs ha hm) (map_subset hg hf hs ha hm.flip)
end Readings
end Detours
