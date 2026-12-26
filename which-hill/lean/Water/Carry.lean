import Water.EdgeShift

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.LocalView
open Paired Paired.Sard

open Last SixCases
open Thread (finiteAt)
open Together (both)

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


open Fare (flatten)
open Detour (P Q)

structure Carries (f g : Plane → ℝ) (T : Plane → Plane) : Prop where
  smooth : ContDiff ℝ ∞ T
  left : T (-1,-1) = (-1,-1)
  right : T (1,1) = (1,1)
  inside : MapsTo T frame frame
  heights : ∀ p, g (T p) = f p

def send (U V : RowLaw) := flatten.map.symm ∘ moved U V ∘ flatten.map

theorem carry {U V : RowLaw} (h : share U V) : Carries U.terrain V.terrain (send U V) := by
  refine ⟨flatten.backward.comp ((diff_moved h).comp flatten.smooth),?_,?_,
    flatten.flip.into.comp ((moved_in U V).comp flatten.into),fun p => ?_⟩
  · simp only [send,Function.comp_apply,flatten.left,still U V (show 1 ≤ |(-1:ℝ)| by norm_num)]
    exact flatten.flip.left
  · simp only [send,Function.comp_apply,flatten.right,still U V (show 1 ≤ |(1:ℝ)| by norm_num)]
    exact flatten.flip.right
  change V.bank (flatten.map (flatten.map.symm (moved U V (flatten.map p)))) =
    U.bank (flatten.map p)
  rw [flatten.map.apply_symm_apply,exact_height h]

namespace Carries
variable {X Y : ℝ → ℝ} {f g : Plane → ℝ} {T : Plane → Plane}
variable (h : Carries f g T)
include h

theorem walk (hw : Walk X Y) :
    Walk (fun t => (T (X t,Y t)).1) (fun t => (T (X t,Y t)).2) := by
  have hc := h.smooth.continuous.comp_continuousOn (hw.1.prodMk hw.2.1)
  refine ⟨hc.fst,hc.snd,?_,?_,?_,?_,fun t ht => ?_⟩
  · simp only [hw.2.2.1,hw.2.2.2.1,h.left]
  · simp only [hw.2.2.1,hw.2.2.2.1,h.left]
  · simp only [hw.2.2.2.2.1,hw.2.2.2.2.2.1,h.right]
  · simp only [hw.2.2.2.2.1,hw.2.2.2.2.2.1,h.right]
  have hi := h.inside (walk_in hw ht)
  rw [← square_eq] at hi
  exact hi

theorem rectifiable (hw : Walk X Y)
    (hv : BoundedVariationOn (fun t => (X t,Y t)) times) :
    BoundedVariationOn (fun t => T (X t,Y t)) times := by
  obtain ⟨k,hk⟩ := Thread.compact_lip h.smooth frame_compact frame_convex
  exact hk.comp_boundedVariationOn (fun _ => walk_in hw) hv

theorem floor (hf : a ∈ floors f) : a ∈ floors g := by
  obtain ⟨X,Y,hw,hi⟩ := hf
  exact ⟨_,_,h.walk hw,fun t ht => (hi t ht).trans_eq (h.heights _).symm⟩

theorem short (hf : finiteAt f a) : finiteAt g a := by
  obtain ⟨X,Y,hw,hi,hv⟩ := hf
  exact ⟨_,_,h.walk hw,fun t ht => (hi t ht).trans_eq (h.heights _).symm,
    h.rectifiable hw hv⟩

theorem bill (hf : feasible f d) : feasible g d := by
  obtain ⟨X,Y,hw,hb⟩ := hf
  refine ⟨_,_,h.walk hw,?_⟩
  simpa only [Prod.mk.eta,h.heights] using hb

theorem joint (hf : both f) : both g := by
  obtain ⟨X,Y,hw,hb,hv⟩ := hf
  refine ⟨_,_,h.walk hw,?_,h.rectifiable hw hv⟩
  simpa only [Prod.mk.eta,h.heights] using hb

end Carries

theorem agree {U V : RowLaw} (h : share U V) (C F D J : Prop) :
    answers U.terrain C F D J ↔ answers V.terrain C F D J := by
  have h₁ := carry h
  have h₂ := carry h.symm
  unfold answers
  rw [show 400 ∈ floors U.terrain ↔ 400 ∈ floors V.terrain from ⟨h₁.floor,h₂.floor⟩,
    show finiteAt U.terrain 400 ↔ finiteAt V.terrain 400 from ⟨h₁.short,h₂.short⟩,
    show feasible U.terrain 400 ↔ feasible V.terrain 400 from ⟨h₁.bill,h₂.bill⟩,
    show both U.terrain ↔ both V.terrain from ⟨h₁.joint,h₂.joint⟩]

end Water.LocalView
