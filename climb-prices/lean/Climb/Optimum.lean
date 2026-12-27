import Climb.Compact
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
open Water Water.Detour Detours
open Detours.Descent (fits Can fits_iff Account)
namespace Climb.Map


variable {x y u v d a b s t c r M η : ℝ} {f g : Plane → ℝ} {k : ℕ} {i j : Bool}
variable {N : Ruler} {p q z : Plane}

theorem in_box {l : ℝ} (hl : 0 < l) (h : fitsR N f d b) (hcost : d + l*b ≤ M) :
    (d,b) ∈ Icc (0:ℝ) M ×ˢ Icc (0:ℝ) (M/l) := by
  obtain ⟨hd,hb⟩ := minimum N h
  exact ⟨⟨by linarith,by linarith [mul_nonneg hl.le hb]⟩,
    ⟨hb,(le_div_iff₀ hl).mpr (by linarith)⟩⟩

theorem optimum (N : Ruler) {l : ℝ} (hf : Admissible f) (hl : 0 < l) :
    ∃ d b, bestR N f l d b := by
  obtain ⟨r,a,h,_⟩ := Price.exists_best hf hl
  have he := from_coord N h
  let cap := r+l*a
  let F := Icc (0:ℝ) cap ×ˢ Icc (0:ℝ) (cap/l) ∩ {p : ℝ × ℝ | fitsR N f p.1 p.2}
  have hc : IsCompact F :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (closed N hf.smooth.continuous)
  have h1 : (r,a) ∈ F := ⟨in_box hl he le_rfl,he⟩
  obtain ⟨p,hp,hm⟩ := hc.exists_isMinOn ⟨_,h1⟩
    (show ContinuousOn (fun p : ℝ × ℝ => p.1+l*p.2) F by fun_prop)
  refine ⟨p.1,p.2,hp.2,?_⟩
  intro d b hd
  rcases le_total (d+l*b) cap with hi|hi
  · exact hm (show (d,b) ∈ F from ⟨in_box hl hd hi,hd⟩)
  exact le_trans (hm h1) hi

theorem attained (hf : Continuous f) (h : fitsR N f d b) : ∃ e, shortestR N f b e := by
  let F := Icc (2:ℝ) d ∩ {e | fitsR N f e b}
  have hc : IsCompact F :=
    isCompact_Icc.inter_right ((closed N hf).preimage (continuous_id.prodMk continuous_const))
  have h1 : d ∈ F := ⟨⟨(minimum N h).1,le_rfl⟩,h⟩
  obtain ⟨e,he,hm⟩ := hc.exists_isMinOn ⟨_,h1⟩ continuous_id.continuousOn
  refine ⟨e,he.2,?_⟩
  intro r hr
  rcases le_total r d with hi|hi
  · exact hm (show r ∈ F from ⟨⟨(minimum N hr).1,hi⟩,hr⟩)
  exact he.1.2.trans hi

end Climb.Map
