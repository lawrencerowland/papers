import Detours.Travel

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Collection
open Waves Waves.Route Jump

open Water.Last Water.Wrap Water.Spiral Ridge

variable {t : ℕ → ℝ} {ε : ℝ} {h w v : ℝ → ℝ}

theorem Align.cover (H : Align t ε h) (u v : ℝ → ℝ) :
    Shield box 800 1 (profile3D (h ∘ land u)) (profile3D (h ∘ land v)) := by
  refine ⟨zero_lt_one,?_⟩
  intro p _ he
  have hd : profile3D (land u) p ≠ profile3D (land v) p :=
    fun eq => he (congrArg h eq)
  rw [same_row,same_row] at hd
  obtain ⟨hp,hg⟩ := limited hd
  obtain ⟨_,hy⟩ := small_bend hg
  have hl : p.re ∈ strip := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hm (w : ℝ → ℝ) : profile3D (h ∘ land w) p ≤ 600 := by
    apply le_trans _ (H.high 600 le_rfl).le
    apply H.order.monotone (a:=profile3D (land w) p)
    rw [same_row,small_transfer _ hp]
    exact (below _ _ hl).trans (low_crest hy)
  apply (Wrap.band 0).blocks (v := (1:ℂ)) (H₀ := 700)
    (by simp;linarith) norm_one _ zero_lt_one (max_le (hm u) (hm v))
  · intro q hq t ht hh
    simp only [band_c,hub,sub_zero,band_q] at hh
    linarith [half_way hp hq ht hh]
  · intro r hr hr'
    simp only [band_c,hub,sub_zero,band_p,band_q,zero_add,mul_one] at hr hr'
    change h (profile3D (land u) r) = h (profile3D (land v) r) ∧
      700 ≤ h (profile3D (land u) r) ∧ 600+1*(2*(Wrap.band 0).q) ≤ h (profile3D (land u) r)
    rw [same_row,same_row,read_hill,read_hill,hr',Complex.ofReal_im,Complex.ofReal_re,
      (spoke _ hr).1,(spoke _ hr).1,band_q,H.high _ (by linarith [(spoke 0 hr).2])]
    exact ⟨rfl,(spoke 0 hr).2,by linarith [(spoke 0 hr).2]⟩
  intro z hz
  simp only [band_c,hub,sub_zero,band_q] at hz
  exact inside_box (by linarith)

theorem Align.records (H : Align t ε h) (hw : Works w) (hv : Works v) :
    same (h ∘ land w) (h ∘ land v) := by
  have hc : Columns (h ∘ land w) (h ∘ land v) := by
    intro x hx E he
    exact same_col w v x hx (h ⁻¹' E) (H.smooth.continuous.measurable he)
  have ht (f : Plane → ℝ) (hf : Admissible f) (z : ℂ) (hz : z ∈ box) : 0 ≤ profile3D f z := by
    by_cases hi : xy z ∈ Sard.inner
    · exact (hf.pos _ hi).le
    exact (hf.rim _ hz hi).ge
  have ha := H.terrain (valid_land hw)
  have hb := H.terrain (valid_land hv)
  exact ⟨hc.law ha.smooth.continuous hb.smooth.continuous,hc,
    (H.cover w v).images box_convex box_bound (ht _ ha) (ht _ hb)⟩

theorem Align.connected (H : Align t ε h) (hw : Works w) : link (h ∘ land w) 400 := by
  have hl : link (land w) 400 := move_link wrap (move_link Last.across (continuum hw))
  obtain ⟨K,hk,hc,ha,hb,hK⟩ := hl
  refine ⟨K,hk,hc,ha,hb,fun p hp => ⟨(hK hp).1,?_⟩⟩
  exact H.pass.symm.le.trans (H.order.monotone (hK hp).2)

end Collection
end Detours
