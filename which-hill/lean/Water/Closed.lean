import Water.MeasureRows
import Water.Around

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Last
open Paired Paired.Sard

local notation "S" => Real.smoothTransition

open Wrap Spiral
variable {u v x y z : ℝ}

/-! A smooth change of map coordinates preserves the question about
actual walks as well as the limiting connected set. -/

variable {f : Plane → ℝ} {d : ℝ} (W : Warp)

theorem move_link (h : link f d) : link (f ∘ W.map) d := by
  obtain ⟨K,hk,hc,h₁,h₂,hs⟩ := h
  refine ⟨W.flip.map '' K,hk.image W.flip.map.continuous,
    hc.image _ W.flip.map.continuous.continuousOn,
    ⟨_,h₁,W.flip.left⟩,⟨_,h₂,W.flip.right⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨W.flip.into (hs hx).1,?_⟩
  simpa only [Function.comp_apply,Warp.flip,Homeomorph.apply_symm_apply] using (hs hx).2

theorem move_floors : floors (f ∘ W.map) = floors f := by
  ext r
  constructor
  · rintro ⟨X,Y,h,hg⟩
    exact ⟨_,_,W.walk h,hg⟩
  rintro ⟨X,Y,h,hg⟩
  refine ⟨_,_,W.flip.walk h,fun t ht => ?_⟩
  simpa only [Function.comp_apply,Warp.flip,Prod.mk.eta,
    Homeomorph.apply_symm_apply] using hg t ht

theorem move_bills : feasible (f ∘ W.map) d ↔ feasible f d := by
  constructor
  · rintro ⟨X,Y,h,hg⟩
    exact ⟨_,_,W.walk h,hg⟩
  rintro ⟨X,Y,h,hg⟩
  refine ⟨_,_,W.flip.walk h,?_⟩
  simpa only [Function.comp_apply,Warp.flip,Prod.mk.eta,
    Homeomorph.apply_symm_apply] using hg

theorem move_outcome (h : alternatives f u) : alternatives (f ∘ W.map) u := by
  obtain ⟨hf,hk,hp,hf',hb⟩ := h
  refine ⟨W.admissible hf,move_link W hk,?_,?_,?_⟩
  · rw [bestPass,move_floors];exact hp
  · rw [move_floors];exact hf'
  intro d;rw [move_bills];exact hb d


@[simp] theorem hub : axle 0 = 0 := rfl

theorem low {z : ℂ} (h : ‖z‖ ≤ 7/20) : xy z ∈ Sard.inner := by
  have hx := abs_le.mp ((Complex.abs_re_le_norm z).trans h)
  have hy := abs_le.mp ((Complex.abs_im_le_norm z).trans h)
  change z.re ∈ Ioo (-2:ℝ) 2 ∧ z.im ∈ Ioo (-2:ℝ) 2
  constructor <;> constructor <;> linarith

theorem turn_size (z : ℂ) : ‖(band 0).turn z‖ = ‖z‖ := by
  simpa only [band_c,hub,sub_zero] using (band 0).turn_circ z

theorem fixed {z : ℂ} (hz : ‖z‖ ≤ 69/200) : (band 0).turn z = z :=
  (band 0).inner (by simpa)

theorem moves (p : Plane) :
    atBand 0 p = p ∨ (p ∈ Sard.inner ∧ atBand 0 p ∈ Sard.inner) := by
  by_cases ht : (band 0).turn (xy.symm p) = xy.symm p
  · exact Or.inl (atBand_fix ht)
  obtain ⟨_,hq⟩ := (band 0).open_annulus ht
  simp only [band_c,hub,sub_zero,band_q] at hq
  have hp := low hq.le
  rw [xy.apply_symm_apply] at hp
  exact Or.inr ⟨hp,low ((turn_size _).trans_le hq.le)⟩

def wrap : Warp where
  map := atBand 0
  smooth := xy.contDiff.comp ((band 0).smooth.comp xy.symm.contDiff)
  backward := xy.contDiff.comp ((band 0).smooth_undo.comp xy.symm.contDiff)
  square := by
    intro p
    rcases moves p with he|⟨ha,hb⟩
    · rw [he]
    exact iff_of_true (inner_sub hb) (inner_sub ha)
  inside := by
    intro p
    rcases moves p with he|⟨ha,hb⟩
    · rw [he]
    exact iff_of_true hb ha
  left := atBand_far (by norm_num) _
  right := atBand_far (by norm_num) _

def hill (u : ℝ) := (raw u ∘ across.map) ∘ wrap.map

theorem outcome (u : ℝ) : alternatives (hill u) u :=
  move_outcome wrap (move_outcome across (full u))

theorem family : ContDiff ℝ ∞ (fun p : ℝ × Plane => hill p.1 p.2) := by
  have hh : ContDiff ℝ ∞ (fun p : ℝ × Plane => (p.1,across.map (wrap.map p.2))) :=
    contDiff_fst.prodMk (across.smooth.comp (wrap.smooth.comp contDiff_snd))
  have he := joint.comp hh
  exact he

theorem read_hill (u : ℝ) (z : ℂ) :
    profile3D (hill u) z = raw u (((band 0).turn z).im,((band 0).turn z).re) := by
  change raw u (across.map (atBand 0 (xy z))) = _
  rw [atBand_eq,xy.symm_apply_apply]
  rfl

end Water.Last
