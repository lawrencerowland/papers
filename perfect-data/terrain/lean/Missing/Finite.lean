import Missing.Knots
import Missing.Quantiles

/-! A smooth change of height that preserves the two summits and fixes
the pass of the comparison hill. It may flatten slopes at finitely many
levels. There is no common derivative bound across finite surveys. -/
noncomputable section
open Filter MeasureTheory Set Topology Real Paired
open scoped ContDiff
namespace Missing
open Paired.Sard Paired.Layout Metric
namespace Survey
variable {x y z m t a b : ℝ} {p : Plane}

open TwoSummits
variable {f g : Plane → ℝ} {F : ℝ → ℝ}

theorem values (hf : Admissible f) (hp : p ∈ frame) : f p ∈ Icc (0:ℝ) 800 := by
  refine ⟨?_,(hf.ceiling _ hp).1⟩
  by_cases hi : p ∈ Sard.inner
  · exact (hf.pos _ hi).le
  rw [hf.rim _ hp hi]

private theorem regraded (hf : Admissible f) (hF : ContDiff ℝ ∞ F)
    (h : StrictMonoOn F (Icc (0:ℝ) 800)) (h0 : F 0 = 0) (h8 : F 800 = 800) :
    Admissible (F ∘ f) := by
  refine ⟨hF.comp hf.smooth,?_,?_,?_,?_,?_⟩
  · intro q hq hi
    rw [Function.comp_apply,hf.rim _ hq hi,h0]
  · intro q hq
    exact h0.symm.trans_lt (h (by norm_num) (values hf (inner_sub hq)) (hf.pos _ hq))
  · rw [Function.comp_apply,hf.left,h8]
  · rw [Function.comp_apply,hf.right,h8]
  intro q hq
  rw [← hf.maxima q hq]
  constructor
  · intro hh
    have hl : ∀ᶠ w in 𝓝[frame] q, (F ∘ f) w ≤ (F ∘ f) q := hh
    filter_upwards [hl,self_mem_nhdsWithin] with w hw hw'
    exact (h.le_iff_le (values hf hw') (values hf hq)).mp hw
  intro hh
  have hl : ∀ᶠ w in 𝓝[frame] q, f w ≤ f q := hh
  filter_upwards [hl,self_mem_nhdsWithin] with w hw hw'
  exact h.monotoneOn (values hf hw') (values hf hq) hw

private theorem measured (hf : Admissible f) (hF : ContDiff ℝ ∞ F)
    (h : StrictMonoOn F (Icc (0:ℝ) 800)) (h0 : F 0 = 0) (h8 : F 800 = 800)
    (hx : x ∈ Icc (0:ℝ) 800) (hz : F x = z) :
    aboveArea (F ∘ f) z = aboveArea f x := by
  rw [area (regraded hf hF h h0 h8),area hf]
  apply measureReal_congr
  filter_upwards [Single.almost_inner] with p hp
  change (z < F (f p)) = (x < f p)
  rw [← hz]
  exact propext (h.lt_iff_lt hx (values hf (inner_sub hp.1)))

private theorem pass_kept (hm : m ∈ Ioo (0:ℝ) 800) (t : ℝ)
    (h : StrictMonoOn F (Icc (0:ℝ) 800)) (he : F m = m) :
    bestPass (F ∘ Single.hill m t) = m := by
  have hval := Single.admissible hm t
  have hi : m ∈ Icc (0:ℝ) 800 := ⟨hm.1.le,hm.2.le⟩
  apply greatest_pass
  intro r
  constructor
  · rintro ⟨X,Y,hw,hh⟩
    obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc
      (by norm_num : (-1:ℝ) ≤ 1) hw.1
      (show (0:ℝ) ∈ Icc (X (-1)) (X 1) by rw [hw.2.2.1,hw.2.2.2.2.1]; norm_num)
    have hv := values hval (walk_in hw hu)
    have hl := hh u hu
    rw [hu'] at hl hv
    have hs := (Single.below hm t 0 (Y u)).trans
      (show Single.spine m 0 ≤ m by simp [Single.spine,Single.crown])
    exact hl.trans ((h.monotoneOn hv hi hs).trans_eq he)
  intro hr
  refine ⟨id,track,along_track,?_⟩
  intro z hz
  have hv := values hval (walk_in along_track hz)
  refine hr.trans (he.symm.trans_le (h.monotoneOn hi hv ?_))
  rw [id_eq,Single.on_spine,Single.flank_full t (abs_le.mpr hz),one_mul]
  exact Single.spine_min hm z

/-- A finite list of real heights, including the desired pass itself if
requested. One competing terrain matches all the readings simultaneously. -/
theorem fit (hg : Admissible g) (hm : m ∈ Ioo (0:ℝ) 800) (S : Finset ℝ) :
    ∃ f, Admissible f ∧ bestPass f = m ∧ ∀ z ∈ S, aboveArea f z = aboveArea g z := by
  obtain ⟨u,X,hX,h0,hm',h8,he⟩ := quantiles hg hm
  let Z := insert m (S.filter fun z => 0 < z ∧ z < 800)
  have hZ : ∀ z ∈ Z, z ∈ Ioo (0:ℝ) 800 := by
    intro z hz
    rcases Finset.mem_insert.mp hz with h|h
    · rwa [h]
    exact (Finset.mem_filter.mp h).2
  obtain ⟨F,hF,hF',hF0,hF8,hFZ⟩ := interpolate hX Z (by norm_num : (0:ℝ) ∈ Icc (0:ℝ) 800)
    (by norm_num : (800:ℝ) ∈ Icc (0:ℝ) 800) (by norm_num) hZ
  rw [h0,h8] at hF'
  rw [h0] at hF0
  rw [h8] at hF8
  have hfm := hFZ m (Finset.mem_insert_self _ _)
  rw [hm'] at hfm
  have hf := Single.admissible hm u
  have ha := regraded hf hF hF' (hF0 0 le_rfl) (hF8 800 le_rfl)
  refine ⟨_,ha,pass_kept hm u hF' hfm,?_⟩
  intro z hz
  rcases le_or_gt z 0 with h|h
  · rw [at_bottom hg h,at_bottom ha h]
  rcases le_or_gt 800 z with h'|h'
  · rw [at_top hg h',at_top ha h']
  have hz' : z ∈ Z := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hz,h,h'⟩)
  obtain ⟨hx,hx'⟩ := he z ⟨h.le,h'.le⟩
  exact (measured hf hF hF' (hF0 0 le_rfl) (hF8 800 le_rfl) hx (hFZ _ hz')).trans hx'

end Survey

/-- No finite list of exact area readings, by itself, can exclude a single
interior pass height. This applies to every survey produced by a terrain
in the original model, including surveys with atoms. -/
theorem finite_readings {g : Sard.Plane → ℝ} (hg : LocalTerrain g)
    (S : Finset ℝ) {m : ℝ} (hm : m ∈ Ioo (0:ℝ) 800) :
    ∃ f, LocalTerrain f ∧ bestPass f = m ∧
      ∀ z ∈ S, (Measure.map f ground).real (Ioi z) = (Measure.map g ground).real (Ioi z) := by
  obtain ⟨k,hk,_,he,_⟩ := local_representative hg
  obtain ⟨f,hf,hp,hs⟩ := Survey.fit hk hm S
  refine ⟨f,⟨⟨univ,isOpen_univ,subset_univ _,hf.smooth.contDiffOn⟩,
    hf.rim,hf.pos,hf.left,hf.right,hf.maxima⟩,hp,?_⟩
  rw [← he]
  exact hs

end Missing
