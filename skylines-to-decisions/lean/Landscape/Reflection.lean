import Certificate.Direct
import Certificate.Aisle
import Certificate.Through

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map Route Route.Gate
open Detours.Descent (Account)
namespace Landscape

variable {N : Ruler} {d b r e : ℝ} {f g : Plane → ℝ}

/-- Turn the square by half a turn. Endpoints are interchanged. -/
def turn (f : Plane → ℝ) : Plane → ℝ := f ∘ Neg.neg

theorem twice (f : Plane → ℝ) : turn (turn f) = f := by
  ext p
  simp [turn]

theorem strip_neg {x : ℝ} (h : x ∈ strip) : -x ∈ strip :=
  ⟨by linarith [h.2], by linarith [h.1]⟩

theorem box_neg {p : Plane} (h : p ∈ frame) : -p ∈ frame := by
  rw [← square_eq] at *
  exact ⟨strip_neg h.1, strip_neg h.2⟩

theorem inner_neg {p : Plane} (h : p ∈ Sard.inner) : -p ∈ Sard.inner := by
  change -p.1 ∈ Ioo (-2:ℝ) 2 ∧ -p.2 ∈ Ioo (-2:ℝ) 2
  exact ⟨⟨by linarith [h.1.2], by linarith [h.1.1]⟩,
    ⟨by linarith [h.2.2], by linarith [h.2.1]⟩⟩

theorem negP : -P = Q := by ext <;> norm_num [P,Q]
theorem negQ : -Q = P := by ext <;> norm_num [P,Q]

theorem local_turn {p : Plane} (h : p ∈ frame)
    (hm : IsLocalMaxOn f frame (-p)) : IsLocalMaxOn (turn f) frame p :=
  IsLocalMaxOn.comp_continuousOn (g:=Neg.neg) hm (fun _ hp => box_neg hp)
    continuous_neg.continuousOn h

theorem turn_ok (hf : Admissible f) : Admissible (turn f) where
  smooth := hf.smooth.comp contDiff_id.neg
  rim p hp he := hf.rim _ (box_neg hp) (by
    intro h; exact he (by simpa using inner_neg h))
  pos _ h := hf.pos _ (inner_neg h)
  left := by change f (-P) = _; rw [negP]; exact hf.right
  right := by change f (-Q) = _; rw [negQ]; exact hf.left
  maxima p hp := by
    change IsLocalMaxOn (turn f) frame p ↔ p = P ∨ p = Q
    constructor
    · intro h
      have m : IsLocalMaxOn f frame (-p) := by
        rw [← twice f]
        exact local_turn (box_neg hp) (by simpa using h)
      have m' : -p = P ∨ -p = Q := (hf.maxima _ (box_neg hp)).mp m
      rcases m' with e|e
      · exact Or.inr (by simpa only [neg_neg,negP] using congrArg Neg.neg e)
      · exact Or.inl (by simpa only [neg_neg,negQ] using congrArg Neg.neg e)
    · intro h
      apply local_turn hp
      apply (hf.maxima _ (box_neg hp)).mpr
      rcases h with rfl|rfl
      · exact Or.inr negP
      · exact Or.inl negQ

theorem turn_law (hf : Admissible f) :
    Measure.map (turn f) ground = Measure.map f ground := by
  have h : (Neg.neg : Plane → Plane) ⁻¹' frame = frame := by
    ext p
    exact ⟨fun hp => by simpa using box_neg (p:=-p) hp,fun hp => box_neg hp⟩
  have eq := (Measure.measurePreserving_neg (volume : Measure Plane)).restrict_preimage
    (show MeasurableSet frame from measurableSet_Icc)
  rw [h] at eq
  rw [turn,ground,square_eq,← Measure.map_map hf.smooth.continuous.measurable
    measurable_neg,eq.map_eq]

/-- Reflect space and reverse time. The distance clock is unchanged. -/
def reverse (T : Journey N P Q d) : Journey N P Q d where
  go t := -T.go (d-t)
  nonneg := T.nonneg
  start := by rw [sub_zero,T.stop,negQ]
  stop := by rw [sub_self,T.start,negP]
  inside t := box_neg (T.inside _)
  speed s t h := by
    have key (p q : Plane) : N.step (-p) (-q) = N.step q p := by
      change N.norm (-p.1 - -q.1) (-p.2 - -q.2) = _
      rw [neg_sub_neg,neg_sub_neg]
      rfl
    rw [key]
    have a := T.speed (d-t) (d-s) (by linarith)
    linarith

/-- The additive correction converts a bill for descent to one for ascent.
    Equal endpoint heights make the final totals equal. -/
theorem back_account {u : ℝ → ℝ} (ends : u 0 = u d) (h : Account u 0 d b) :
    Account (fun t => u (d-t)) 0 d b := by
  obtain ⟨w,hw,hi⟩ := h
  refine ⟨fun t => -w (d-t)-u (d-t),?_,?_⟩
  · simp only [sub_self,sub_zero,ends]
    linarith
  intro s t hs hst ht
  obtain ⟨j,k⟩ := hi (d-t) (d-s) (by linarith) (by linarith) (by linarith)
  constructor <;> linarith

theorem fits_turn (hf : Admissible f) (h : fitsR N f d b) :
    fitsR N (turn f) d b := by
  obtain ⟨T,hT⟩ := h
  refine ⟨reverse T,?_⟩
  have h0 : (f ∘ T.go) 0 = (f ∘ T.go) d := by
    rw [Function.comp_apply,Function.comp_apply,T.start,T.stop]
    exact hf.left.trans hf.right.symm
  simpa only [turn,Function.comp_def,reverse,neg_neg] using back_account h0 hT

/-- This is equality of feasible pairs, without any attainment assumption. -/
theorem record (hf : Admissible f) (N : Ruler) (d b : ℝ) :
    fitsR N f d b ↔ fitsR N (turn f) d b :=
  ⟨fits_turn hf,fun h => by simpa only [twice] using fits_turn (turn_ok hf) h⟩

end Landscape
