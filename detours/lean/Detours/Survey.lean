import Detours.RidgePass

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour


open Water.Last Real
namespace Ridge

open Water.Wrap Water.Spiral
variable {w v : ℝ → ℝ}

def land (w : ℝ → ℝ) := (base w ∘ across.map) ∘ wrap.map

theorem valid_land (hw : Works w) : Admissible (land w) :=
  wrap.admissible (across.admissible (admissible hw))

theorem summit_pass (hw : Works w) : bestPass (land w) = 400 := by
  rw [bestPass,land,move_floors,move_floors]
  exact pass hw

theorem fixed_outcome (hw : Works w) (ho : Oscillates w) : alternatives (land w) 1 :=
  move_outcome wrap (move_outcome across (outcome hw ho))

theorem reveal (w : ℝ → ℝ) (z : ℂ) :
    profile3D (land w) z =
      base w (((Wrap.band 0).turn z).im,((Wrap.band 0).turn z).re) := by
  change base w (across.map (atBand 0 (xy z))) = _
  rw [atBand_eq,xy.symm_apply_apply]
  rfl

/-- After the common twist only the unchanged core can carry a difference. -/
theorem same_row (w : ℝ → ℝ) (z : ℂ) :
    profile3D (land w) z = profile3D (hill (w z.re)) z := by
  rw [reveal]
  let u := w (((Wrap.band 0).turn z).re)
  have he : base w (((Wrap.band 0).turn z).im,((Wrap.band 0).turn z).re) =
      profile3D (hill u) z := (read_hill u z).symm
  rw [he]
  by_contra h
  have hz := (limited h).1
  have hu : u = w z.re := by unfold u; rw [fixed (by linarith : ‖z‖ ≤ 69/200)]
  exact h (by rw [hu])

theorem same_col (w v : ℝ → ℝ) : Columns (land w) (land v) := by
  have he (u : ℝ → ℝ) (x : ℝ) :
      (fun y => land u (x,y)) = (fun y => hill (u x) (x,y)) := by
    ext y
    simpa only [profile3D,xy,Complex.equivRealProdCLM_apply] using same_row u (⟨x,y⟩:ℂ)
  intro x hx E hE
  unfold column
  rw [he w x,he v x]
  exact preserved (w x) (v x) _ hx E hE

theorem cover (u v : ℝ → ℝ) :
    Shield box 800 1 (profile3D (land u)) (profile3D (land v)) := by
  refine ⟨zero_lt_one,?_⟩
  intro p _ he
  rw [same_row,same_row] at he
  obtain ⟨hp,hg⟩ := limited he
  obtain ⟨_,hy⟩ := small_bend hg
  have hl : p.re ∈ strip := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hm (w : ℝ → ℝ) : profile3D (land w) p ≤ 600 := by
    rw [same_row,small_transfer _ hp]
    exact (below _ _ hl).trans (low_crest hy)
  apply (Wrap.band 0).blocks (v := (1:ℂ)) (H₀ := 700)
    (by simp;linarith) norm_one _ zero_lt_one (max_le (hm u) (hm v))
  · intro q hq t ht hh
    simp only [band_c,hub,sub_zero,band_q] at hh
    linarith [half_way hp hq ht hh]
  · intro r hr hr'
    simp only [band_c,hub,sub_zero,band_p,band_q,zero_add,mul_one] at hr hr'
    rw [same_row,same_row,read_hill,read_hill,hr',Complex.ofReal_im,Complex.ofReal_re,
      (spoke _ hr).1,(spoke _ hr).1,band_q]
    exact ⟨rfl,(spoke 0 hr).2,by linarith [(spoke 0 hr).2]⟩
  intro z hz
  simp only [band_c,hub,sub_zero,band_q] at hz
  exact inside_box (by linarith)

theorem records (hw : Works w) (hv : Works v) : same (land w) (land v) := by
  have ht (f : Plane → ℝ) (hf : Admissible f) (z : ℂ) (hz : z ∈ box) : 0 ≤ profile3D f z := by
    by_cases hi : xy z ∈ Sard.inner
    · exact (hf.pos _ hi).le
    exact (hf.rim _ hz hi).ge
  exact ⟨(same_col w v).law (valid_land hw).smooth.continuous (valid_land hv).smooth.continuous,
    same_col w v, (cover w v).images box_convex box_bound
      (ht _ (valid_land hw)) (ht _ (valid_land hv))⟩

theorem constant (u : ℝ) : Works (fun _ => u) :=
  ⟨smooth u,fun _ hy => east_cont u hy⟩

theorem reference (hw : Works w) : same (land w) (hill 0) := by
  have he : Last.hill 0 = land (fun _ => 0) := rfl
  rw [he]
  exact records hw (constant 0)
end Ridge
end Detours
