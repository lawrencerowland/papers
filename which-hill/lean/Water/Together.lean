import Water.Cadence

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Together
open Paired Paired.Sard

open Last Thread

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}

/-! Two existence statements can have different witnesses.
Here is the stronger question asking for one and the same route. -/

def both (f : Plane → ℝ) : Prop :=
  ∃ X Y, Walk X Y ∧ Within (fun t => f (X t,Y t)) 400 ∧
    BoundedVariationOn (fun t => (X t,Y t)) times

variable {f : Plane → ℝ}

theorem dry {X Y : ℝ → ℝ} (hf : Admissible f) (hw : Walk X Y)
    (hb : Within (fun t => f (X t,Y t)) 400) (t : ℝ) (ht : t ∈ times) :
    400 ≤ f (X t,Y t) := by
  have hl := includes_drop hb ht
  rw [hw.2.2.1,hw.2.2.2.1,hf.left] at hl
  linarith

theorem finite (hf : Admissible f) (h : both f) : finiteAt f 400 := by
  obtain ⟨X,Y,hw,hb,hv⟩ := h
  exact ⟨X,Y,hw,dry hf hw hb,hv⟩

theorem afford (h : both f) : feasible f 400 := by
  obtain ⟨X,Y,hw,hb,_⟩ := h
  exact ⟨X,Y,hw,hb⟩

theorem payable (hf : Admissible f) (h : feasible f 400) : 400 ∈ floors f := by
  obtain ⟨X,Y,hw,hb⟩ := h
  exact ⟨X,Y,hw,dry hf hw hb⟩

theorem from_smooth (h : optimum f) : both f := by
  obtain ⟨X,Y,hw,_,hb,hs⟩ := h
  obtain ⟨k,hl⟩ := compact_lip hs (K := times) isCompact_Icc (convex_Icc _ _)
  exact ⟨X,Y,hw,hb,lip_to_bv hl⟩

theorem move (W : Wrap.Warp) (h : both (f ∘ W.map)) : both f := by
  obtain ⟨X,Y,hw,hb,hv⟩ := h
  have hc : Convex ℝ frame := by
    rw [← square_eq];exact (convex_Icc _ _).prod (convex_Icc _ _)
  obtain ⟨k,hk⟩ := compact_lip W.smooth frame_compact hc
  exact ⟨_,_,W.walk hw,hb,hk.comp_boundedVariationOn (fun _ => walk_in hw) hv⟩

end Water.Together
