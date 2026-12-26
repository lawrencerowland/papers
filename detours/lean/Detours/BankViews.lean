import Detours.BankMaxima

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Bank


open Waves Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

variable {L M : ℝ → ℝ} {N : Plan} {x y : ℝ} {p : ℂ}

theorem read_map (N : Plan) (L : ℝ → ℝ) (z : ℂ) :
    profile3D (mapHill N L) z =
      plain N L (((Wrap.band 0).turn z).im,((Wrap.band 0).turn z).re) := by
  change plain N L (across.map (atBand 0 (xy z))) = _
  rw [atBand_eq,xy.symm_apply_apply]
  rfl

theorem near_origin (hL : Slider L) (hM : Slider M)
    (h : plain N L (p.im,p.re) ≠ plain N M (p.im,p.re)) : ‖p‖ < 1/4 := by
  obtain ⟨hy,_,hx⟩ := if_changed hL hM h
  nlinarith [Hills.norm_formula p,sq_abs p.im,abs_nonneg p.im,hy.1,hy.2]

theorem located (hL : Slider L) (hM : Slider M)
    (h : profile3D (mapHill N L) p ≠ profile3D (mapHill N M) p) :
    ‖p‖ < 1/4 ∧ plain N L (p.im,p.re) ≠ plain N M (p.im,p.re) := by
  rw [read_map,read_map] at h
  have hs := near_origin hL hM h
  rw [turn_size] at hs
  rw [fixed (show ‖p‖ ≤ 69/200 by linarith)] at h
  exact ⟨hs,h⟩

theorem matched (N : Plan) (hL : Slider L) (hM : Slider M) (x y : ℝ) :
    (mapHill N L (x,y) = mapHill N M (x,y) ∧ plain N L (y,x) = plain N M (y,x)) ∨
    (mapHill N L (x,y) = plain N L (y,x) ∧ mapHill N M (x,y) = plain N M (y,x)) := by
  let z : ℂ := ⟨x,y⟩
  have hf (U : ℝ → ℝ) : mapHill N U (x,y) = profile3D (mapHill N U) z := by
    unfold profile3D;rw [xy,Complex.equivRealProdCLM_apply]
  rw [hf,hf]
  by_cases hs : ‖z‖ < 1/4
  · right
    rw [read_map,read_map,fixed (by linarith : ‖z‖ ≤ 69/200)]
    exact ⟨rfl,rfl⟩
  left
  exact ⟨by_contra fun he => hs (located hL hM he).1,
     by_contra fun he => hs (near_origin (p := z) hL hM he)⟩

theorem columns (hn : Slow (frequency N)) (hL : Slider L) (hM : Slider M) :
    Columns (mapHill N L) (mapHill N M) := by
  intro x _ E hE
  refine column_cancel
    (show Continuous (fun y => plain N L (y,x)) from (smooth_plain hn hL).continuous.comp
      (continuous_id.prodMk continuous_const))
    (show Continuous (fun y => plain N M (y,x)) from (smooth_plain hn hM).continuous.comp
      (continuous_id.prodMk continuous_const)) continuous_id ?_
    (same_row_law N hL hM x) E hE
  exact fun y _ => matched _ hL hM x y

theorem blocks (N : Plan) (hL : Slider L) (hM : Slider M) :
    Shield box 800 1 (profile3D (mapHill N L)) (profile3D (mapHill N M)) := by
  refine ⟨zero_lt_one,?_⟩
  intro p _ he
  obtain ⟨hp,hg⟩ := located hL hM he
  have hy := (if_changed hL hM hg).1
  have hl : p.re ∈ strip := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hm (Z : ℝ → ℝ) : profile3D (mapHill N Z) p ≤ 600 := by
    rw [read_map,fixed (by linarith : ‖p‖ ≤ 69/200)]
    exact (plain_max _ _ _ hl).trans (low_crest ⟨hy.1,by linarith [hy.2]⟩)
  apply (Wrap.band 0).blocks (v := (1:ℂ)) (H₀ := 700)
    (by simp;linarith) norm_one _ zero_lt_one (max_le (hm L) (hm M))
  · intro q hq t ht hh
    simp only [band_c,hub,sub_zero,band_q] at hh
    linarith [half_way hp hq ht hh]
  · intro r hr hr'
    simp only [band_c,hub,sub_zero,band_p,band_q,zero_add,mul_one] at hr hr'
    have hv : 1/32 ≤ ‖r‖ := by linarith [hr.1]
    rw [read_map,read_map,hr',Complex.ofReal_im,Complex.ofReal_re,
      plain_right _ _ _ hv,plain_right _ _ _ hv,(spoke _ hr).1,band_q]
    exact ⟨rfl,(spoke 0 hr).2,by linarith [(spoke 0 hr).2]⟩
  intro z hz
  simp only [band_c,hub,sub_zero,band_q] at hz
  exact inside_box (by linarith)

theorem shared (hn : Slow (frequency N)) (hL : Slider L) (hM : Slider M) :
    Last.same (mapHill N L) (mapHill N M) := by
  have ht (f : Plane → ℝ) (hf : Admissible f) (z : ℂ) (hz : z ∈ box) : 0 ≤ profile3D f z := by
    by_cases hi : xy z ∈ Sard.inner
    · exact (hf.pos _ hi).le
    exact (hf.rim _ hz hi).ge
  exact ⟨(columns hn hL hM).law (ok_hill hn hL).smooth.continuous (ok_hill hn hM).smooth.continuous,
    columns hn hL hM, (blocks N hL hM).images box_convex box_bound
      (ht _ (ok_hill hn hL)) (ht _ (ok_hill hn hM))⟩

end Bank
end Detours
