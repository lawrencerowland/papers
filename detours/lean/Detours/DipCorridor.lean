import Detours.DipLevels

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Descent

open Ridge Waves
open Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

variable {w : ℝ → ℝ} {p : Plane} {x y δ d s t : ℝ}
def Y (p : Plane) := (wrap.map p).1

theorem Y_cont : Continuous Y := continuous_fst.comp wrap.map.continuous

@[simp] theorem Y_left : Y P = -1 := by rw [Y,wrap.left]
@[simp] theorem Y_right : Y Q = 1 := by rw [Y,wrap.right]

theorem upright (hx : |x| ≤ 3/16) (hy : y ∈ Icc (0:ℝ) (1/128)) :
    wrap.map (y,x) = (y,x) := by
  rcases hy.1.eq_or_lt with h|h
  · subst y
    apply atBand_fix (h := 0)
    apply Last.fixed
    let z : ℂ := xy.symm (0,x)
    have he : z.re = 0 := rfl
    have he' : z.im = x := rfl
    have ha := Hills.norm_formula z
    rw [he,he'] at ha
    change ‖z‖ ≤ 69/200
    have hi := abs_le.mp hx
    nlinarith [hi.1,hi.2]
  exact unturned hx ⟨h,hy.2⟩

theorem unrolled (w : ℝ → ℝ) (hx : |x| ≤ 3/16) (hy : y ∈ Icc (0:ℝ) (1/128)) :
    land w (y,x) = base w (x,y) := by
  change base w (across.map (wrap.map (y,x))) = _
  rw [upright hx hy]
  rfl

theorem local_gate (hp : p ∈ dry (land w) (400-δ)) (hy : y ∈ Ioc (0:ℝ) (1/128))
    (hd : δ < 400*S (y/2)) (he : Y p = y) :
    p.1 = y ∧ |p.2| ≤ 3/16 ∧ |p.2 - centre w y| < 1/16 := by
  have hh := gate hp hy hd he
  have hw : |p.2| ≤ 3/16 := by
    unfold centre at hh
    linarith [abs_sub_abs_le_abs_sub p.2 (east (w y) y),
      east_small (w y) (by linarith [hy.2] : y ≤ 1/2)]
  have hz : |(wrap.map p).2| ≤ 3/16 := by
    have hm := hp.2
    change 400-δ ≤ base w ((wrap.map p).2,(wrap.map p).1) at hm
    unfold Y at he
    rw [he] at hm
    have h := trapped hy hd hm
    unfold centre at h
    linarith [abs_sub_abs_le_abs_sub (wrap.map p).2 (east (w y) y),
      east_small (w y) (by linarith [hy.2] : y ≤ 1/2)]
  have he' : p = (y,(wrap.map p).2) := wrap.map.injective
    ((show wrap.map p = (y,(wrap.map p).2) from Prod.ext he rfl).trans
    (unturned hz hy).symm)
  exact ⟨congrArg Prod.fst he',hw,hh⟩

theorem on_bar (w : ℝ → ℝ) (h : Y p = 0) : land w p ≤ 400 := by
  have he : (wrap.map p).1 = 0 := h
  change raw (w (wrap.map p).1) ((wrap.map p).2,(wrap.map p).1) ≤ 400
  rw [he]
  exact (below _ _ (show (0:ℝ) ∈ strip by norm_num [strip])).trans_eq pass_row

variable {T : Trip yard P Q d}

theorem covered_walk (hw : Works w) (hT : Account (land w ∘ T.go) 0 d (400+δ))
    (hs : s ∈ Icc (0:ℝ) d) : T.go s ∈ dry (land w) (400-δ) := by
  obtain ⟨v,hb,hv⟩ := hT
  have hh := (hv 0 _ le_rfl hs.1 hs.2).2
  simp only [Function.comp_apply,T.start,P,(valid_land hw).left] at hh
  refine ⟨(T.inside _).1,?_⟩
  linarith [(hv _ _ hs.1 hs.2 le_rfl).1]

theorem after_pass (hw : Works w) (hT : Account (land w ∘ T.go) 0 d (400+δ))
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ d) (hy : 0 ≤ Y (T.go s)) :
    land w (T.go s) - land w (T.go t) ≤ δ := by
  obtain ⟨r,hr,hz⟩ := intermediate_value_Icc hs
    (Y_cont.comp T.lipschitz.continuous).continuousOn
    (show (0:ℝ) ∈ Icc ((Y ∘ T.go) 0) ((Y ∘ T.go) s) from
      ⟨by simp [T.start],hy⟩)
  have hh := on_bar w hz
  obtain ⟨v,hb,hv⟩ := hT
  have h1 := (hv 0 r le_rfl hr.1 (hr.2.trans (hst.trans ht))).2
  have h2 := (hv r s hr.1 hr.2 (hst.trans ht)).1
  have h3 := (hv s t hs hst ht).2
  have h4 := (hv t d (hs.trans hst) ht le_rfl).1
  simp only [Function.comp_apply,T.start,P,(valid_land hw).left] at h1 h3
  linarith

end Descent
end Detours
