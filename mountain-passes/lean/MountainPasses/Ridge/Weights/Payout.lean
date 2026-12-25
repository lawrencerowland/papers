import MountainPasses.Ridge.Weights.Costs

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal ComplexConjugate
namespace MountainPasses.Ridge

variable {n : ℕ} {i : Fin (n+1)} {j : Fin n} {k l : ℕ} {x y : ℝ} {z : ℂ}
variable {b : Fin n → ℝ}

variable {p : Fin n → ℝ}

variable {w : ℝ → ℝ} {t : ℝ} {m : Plan w b}
variable {u : Fin (n+1) → ℝ → ℝ}
open Knot

theorem measurable_cut {s : Set ℝ} {f : ℝ → ℝ} (hs : MeasurableSet s)
    (hf : ContinuousOn f s) : Measurable (s.indicator f) := by
  classical
  exact hf.measurable_piecewise (g := fun _ => 0) continuousOn_const hs

theorem reflect_slice (m : Plan w b) {P : ℂ → ℝ} {D : ℝ → ℝ}
    (h : Slices m.F (lane i) P D) (hP : Measurable P) :
    Slices m.F (lane i) (fun z => P (conj z)) D := by
  intro g hg
  have hm : Measurable (fun z => ENNReal.ofReal (P z) * g (m.F z)) :=
    hP.ennreal_ofReal.mul (hg.comp m.cont.measurable)
  have he := Complex.conjLIE.measurePreserving.setLIntegral_comp_preimage
    (lane_open i).measurableSet hm
  have hx : Complex.conjLIE ⁻¹' lane i = lane i := by ext z; rfl
  rw [hx] at he
  change (∫⁻ z in lane i, ENNReal.ofReal (P (conj z)) * g (m.F (conj z))) = _ at he
  simp_rw [m.even] at he
  exact he.trans (h _ hg)

def payout (b : Fin n → ℝ) (u : Fin (n+1) → ℝ → ℝ) (p : Fin n → ℝ) (i : Fin (n+1)) :=
  zone.indicator fun t => due b u p i t * blend t

theorem payout_nn (hb : Frame b) (hu : Shares u) (hp : p ∈ chamber b) (i : Fin (n+1)) (t : ℝ) :
    0 ≤ payout b u p i t :=
  indicator_nonneg (fun _ ht => mul_nonneg (due_pos hb hu hp i (zone_sub ht)).le
    (blend_mem _).1) t

theorem payout_meas (hb : Frame b) (hu : Shares u) (hp : p ∈ chamber b) (i : Fin (n+1)) :
    Measurable (payout b u p i) :=
  measurable_cut measurableSet_Icc (((due_cont hb hu hp i).mono zone_sub).mul
    blend_sm.continuous.continuousOn)

theorem payout_eq (ht : t ≤ 1) : payout b u p i t = due b u p i t * blend t := by
  rcases le_or_gt start t with h|h
  · exact indicator_of_mem (show t ∈ zone from ⟨h,ht⟩) _
  rw [payout,indicator_of_notMem (fun hh : t ∈ zone => h.not_ge hh.1),blend_zero h.le,mul_zero]

namespace Recipe
variable (r : Recipe m u)

theorem fund_slice (hp : p ∈ chamber b) (i : Fin (n+1)) :
    Slices m.F (lane i) (r.fund p) (payout b u p i) := by
  let f := fun t => (r.d * slope b p) * blend t
  let g := zone.indicator fun t => r.residual p i t * blend t
  have hf : Measurable f := measurable_const.mul blend_sm.continuous.measurable
  have hg : Measurable g := measurable_cut measurableSet_Icc
    ((r.residual_cont hp i).mul blend_sm.continuous.continuousOn)
  have hf' (t) : 0 ≤ f t := mul_nonneg (mul_pos r.dpos (slope_pos r.frame hp)).le (blend_mem _).1
  have hg' (t) : 0 ≤ g t := indicator_nonneg (fun t ht =>
    mul_nonneg (r.residual_pos hp i ht).le (blend_mem _).1) t
  have h₁ := (r.ground.gives i).weight hf r.ground.nonneg (r.ground.den_nn i)
  have h₂ := ((r.extra i).gives i).weight hg (r.extra i).nonneg ((r.extra i).den_nn i)
  have h := h₁.add h₂ m.cont.measurable
    (r.ground.smooth.continuous.measurable.mul (hf.comp m.cont.measurable))
    ((r.ground.den_sm i).continuous.measurable.mul hf)
    (fun _ => mul_nonneg (r.ground.nonneg _) (hf' _))
    (fun _ => mul_nonneg ((r.extra i).nonneg _) (hg' _))
    (fun _ => mul_nonneg (r.ground.den_nn _ _) (hf' _))
    (fun _ => mul_nonneg ((r.extra i).den_nn _ _) (hg' _))
  have he (t) (ht : t ≤ 1) : g t = r.residual p i t * blend t := by
    rcases le_or_gt start t with h|h
    · exact indicator_of_mem (show t ∈ zone from ⟨h,ht⟩) _
    rw [show g t = 0 from indicator_of_notMem (fun hh : t ∈ zone => h.not_ge hh.1) _,
      blend_zero h.le,mul_zero]
  apply h.congr (lane_open _).measurableSet
  · intro z hz
    dsimp only
    rw [fund,r.raw_lane p hz,he _ (m.top z)]
    unfold f
    ring
  intro t ht
  dsimp only
  rw [payout_eq ht,he _ ht]
  unfold f
  rcases le_or_gt start t with hs|hs
  · have hpos := (r.full i t ⟨hs,ht⟩).ne'
    unfold residual
    field_simp
    ring
  simp [blend_zero hs.le]

theorem pool_slice (hp : p ∈ chamber b) (i : Fin (n+1)) :
    Slices m.F (lane i) (r.pool p) (payout b u p i) := by
  have h := r.fund_slice hp i
  have hm := (r.fund_sm.slice hp).continuous.measurable
  have hh := reflect_slice m h hm
  have hn := payout_nn r.frame r.shares hp i
  have he := h.add hh m.cont.measurable hm (payout_meas r.frame r.shares hp i)
    (r.fund_nn hp) (fun _ => r.fund_nn hp _) hn hn
  apply (he.weight (k := fun _ => 1/2) measurable_const
    (fun _ => add_nonneg (r.fund_nn hp _) (r.fund_nn hp _))
    (fun _ => add_nonneg (hn _) (hn _))).congr (lane_open _).measurableSet (fun _ _ => rfl)
  intro t _
  dsimp
  ring

end Recipe
end MountainPasses.Ridge
