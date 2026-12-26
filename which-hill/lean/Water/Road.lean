import Water.Ascent

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Fare
open Paired Paired.Sard

open Last RootRidge FixedFloor
open scoped NNReal

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


open Down (Trail chart unit)
open Detour (P Q)

variable {p q w : Plane} {f : Plane → ℝ} {L J R : ℝ}

/-! Four timed pieces. Reuse the descent account for a trail.
The constants account for changes of norm in fixed charts only. -/

def zone (f : Plane → ℝ) :=
  {w : ℂ | chart w ∈ frame ∧ 400 ≤ f (chart w)}
def stretch : ℝ := max 1 (‖chart.symm.toContinuousLinearMap‖)
def back : ℝ := 2 * stretch * max 1 (‖chart.toContinuousLinearMap‖)
def Road (f : Plane → ℝ) (p q : Plane) (d L : ℝ) : Prop :=
  ∃ T : Trail (zone f) (f ∘ chart) (chart.symm p) (chart.symm q) d, T.K ≤ stretch * L

theorem stretch_pos : 0 < stretch := zero_lt_one.trans_le (le_max_left ..)
theorem back_pos : 0 < back := by
  have := stretch_pos
  unfold back;positivity

namespace Road

theorem larger (h : Road f p q d L) (e : L ≤ R) : Road f p q d R := by
  obtain ⟨T,ht⟩ := h
  exact ⟨T,ht.trans (mul_le_mul_of_nonneg_left e stretch_pos.le)⟩

theorem chain (h : Road f p q a L) (k : Road f q w b J) :
    Road f p w (a+b) (2*max L J) := by
  obtain ⟨T,ht⟩ := h
  obtain ⟨U,hu⟩ := k
  refine ⟨T.join U,?_⟩
  change 2*max T.K U.K ≤ _
  rw [mul_left_comm, mul_max_of_nonneg _ _ stretch_pos.le]
  exact mul_le_mul_of_nonneg_left (max_le_max ht hu) (by norm_num)

theorem backtrack (h : Road f p q a L) : Road f q p (a+f q-f p) L := by
  obtain ⟨T,ht⟩ := h
  have he : Road f q p (a+(f ∘ chart) (chart.symm q)-(f ∘ chart) (chart.symm p)) L :=
    ⟨T.reverse,ht⟩
  simpa only [Function.comp_apply,chart.apply_symm_apply] using he

theorem full (h : Road f P Q d L) : limited f 400 d (back*L) := by
  obtain ⟨T,ht⟩ := h
  let p := chart ∘ T.itinerary
  have hp : LipschitzOnWith _ p times := chart.lipschitz.lipschitzOnWith.comp
    (T.pace.comp Down.clock_pace Down.clock_in) (mapsTo_univ _ _)
  have hl := nonneg_of_mul_nonneg_right (T.rate.trans ht) stretch_pos
  refine ⟨mul_nonneg back_pos.le hl,fun t => (p t).1,fun t => (p t).2,?_,
    fun _ h' => (T.travel h').2,?_,T.within⟩
  · refine ⟨hp.continuousOn.fst,hp.continuousOn.snd,?_,?_,?_,?_,fun t h' => ?_⟩
    · simp [p]
    · simp [p]
    · simp [p]
    · simp [p]
    exact (show p t ∈ strip ×ˢ strip by rw [square_eq];exact (T.travel h').1)
  refine (length_bound hp).trans (ENNReal.ofReal_le_ofReal ?_)
  simp only [NNReal.coe_mul,NNReal.coe_mk,mul_one,coe_nnnorm]
  unfold back
  linarith only [mul_le_mul (le_max_right 1 ‖chart.toContinuousLinearMap‖) ht T.rate
    (show 0 ≤ max 1 ‖chart.toContinuousLinearMap‖ by positivity)]

end Road

open FixedFloor.Bridge (within_span span_size)
variable {E : ℝ}

/-- Traverse a single piece with either orientation. -/
theorem leg (p : ℝ → Plane)
    (hs : ∀ t ∈ uIcc a b, p t ∈ frame ∧ 400 ≤ f (p t))
    (hl : 0 ≤ L)
    (hk : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, dist (p x) (p y) ≤ L*dist x y)
    (he : 0 ≤ E)
    (hd : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, (a ≤ b → x ≤ y) → (b ≤ a → y ≤ x) →
      f (p x) - f (p y) ≤ E * dist x y) :
    Road f (p a) (p b) (E*dist a b) (L*dist a b) := by
  refine ⟨⟨fun t => chart.symm (p (Bridge.along a b t)),fun t => E*dist a b*t,
    stretch*(L*dist a b),mul_nonneg stretch_pos.le (by positivity),by simp [Bridge.along],
    by simp [Bridge.along],?_,by simp,by simp,?_⟩,le_rfl⟩
  · intro t ht
    simp only [zone,mem_setOf_eq,chart.apply_symm_apply]
    exact hs _ (within_span ht)
  intro s ht t hu h
  have hx : Bridge.along a b s ∈ uIcc a b := within_span ht
  have hy : Bridge.along a b t ∈ uIcc a b := within_span hu
  have hz := hd _ hx _ hy
    (fun h' => by unfold Bridge.along;nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')])
    (fun h' => by unfold Bridge.along;nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')])
  have hpr := chart.symm.lipschitz.dist_le_mul (p (Bridge.along a b s)) (p (Bridge.along a b t))
  have hs' := hpr.trans (mul_le_mul (le_max_right 1 ‖chart.symm.toContinuousLinearMap‖)
    (hk _ hx _ hy) dist_nonneg stretch_pos.le)
  rw [span_size a b h] at hs' hz
  rw [Function.comp_apply,Function.comp_apply,chart.apply_symm_apply,chart.apply_symm_apply,
    ← mul_sub]
  refine ⟨hs'.trans_eq ?_,mul_le_mul_of_nonneg_left h (by positivity),hz.trans_eq ?_⟩
  · unfold stretch;ring
  ring

theorem climb {p : ℝ → Plane} (hab : a ≤ b)
    (hs : ∀ t ∈ Icc a b, p t ∈ frame ∧ 400 ≤ f (p t)) (hl : 0 ≤ L)
    (hk : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist (p x) (p y) ≤ L*dist x y)
    (hr : MonotoneOn (f ∘ p) (Icc a b)) :
    Road f (p a) (p b) 0 (L*(b-a)) := by
  have hh := leg (a:=a) (b:=b) (E:=0) (f:=f) p (by rwa [uIcc_of_le hab]) hl
    (by rwa [uIcc_of_le hab]) le_rfl (by
      rw [uIcc_of_le hab]
      intro _ hx _ hy h _
      rw [zero_mul]
      exact sub_nonpos.mpr (hr hx hy (h hab)))
  rwa [zero_mul,dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hab)] at hh

theorem climb_back {p : ℝ → Plane} (hab : a ≤ b)
    (hs : ∀ t ∈ Icc a b, p t ∈ frame ∧ 400 ≤ f (p t)) (hl : 0 ≤ L)
    (hk : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist (p x) (p y) ≤ L*dist x y)
    (hr : AntitoneOn (f ∘ p) (Icc a b)) :
    Road f (p b) (p a) 0 (L*(b-a)) := by
  have hh := leg (a:=b) (b:=a) (E:=0) (f:=f) p (by rwa [uIcc_comm,uIcc_of_le hab]) hl
    (by rwa [uIcc_comm,uIcc_of_le hab]) le_rfl (by
      rw [uIcc_comm,uIcc_of_le hab]
      intro _ hx _ hy _ h
      rw [zero_mul]
      exact sub_nonpos.mpr (hr hy hx (h hab)))
  rwa [zero_mul,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hab)] at hh

end Water.Fare
