import Water.PolarCost

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal
namespace Water.Down
open MountainPasses

/-! A maximum principle for the cost of descent. The exceptional
set is taken for one fixed measure on the same compact core. -/

structure Controlled (Ω : Set ℂ) (f : ℂ → ℝ) (σ : ℝ → ℝ)  : Prop extends Region Ω f where
  compact : ∀ a : ℝ, 0 < a → IsCompact (core Ω f a)
  change : ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y ≤ 1 →
    ‖fderiv ℝ f x-fderiv ℝ f y‖ ≤ M * σ (dist x y)

variable {Ω : Set ℂ} {f u : ℂ → ℝ} {σ : ℝ → ℝ} {P Q x z : ℂ} {a b t R M : ℝ}

theorem Front.exceptional_cost (H : Front Ω f u a t x z) (hf : Controlled Ω f σ)
    (hs : Modulus σ) (hd : osgood σ = ⊤) (hu : Dominated Ω f u)
    (hl : ∀ w ∈ Ω, IsLocalMax f w → u w ≤ b)
    (ha : 0 < a) (hb : b < t) (ht : t < u x) :
    t ∈ exceptional ((volume.restrict (core Ω f a)).map u) := by
  obtain ⟨M,hM,hg⟩ := hf.change
  have h0 := H.critical hf.toRegion hu
  obtain ⟨R,hr,hK,hit⟩ := H.circles hf.toRegion hu hl hb ht
  have hk := hf.compact a ha
  have hI : core Ω f a ⊆ Ω := fun _ h => h.1
  have hh : ContinuousOn u (core Ω f a) := (hu.continuous hf.toRegion).mono hI
  have hosc (r : ℝ) (hr' : r ∈ Ioo (0:ℝ) R) :
      ∀ y ∈ sphere z r, ∀ v ∈ sphere z r, |u y-u v| ≤ M * σ r * dist y v := by
    have hi := (closedBall_subset_closedBall hr'.2.le).trans (hK.trans hI)
    have hr1 := hr'.2.le.trans hr.2
    have hm := zero_lt_one.trans_le hM
    have hc := mul_pos hm (hs.pos hr'.1 hr1)
    intro y hy v hv
    apply hu.osc hf.toRegion (convex_closedBall z r) hi
      (sphere_subset_closedBall hy) (sphere_subset_closedBall hv) hc.le
    intro w hw
    have h1 := (mem_closedBall.mp hw).trans hr1
    have h2 := hg w (hi hw) z H.in_open h1
    rw [h0,sub_zero] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left
      (hs.mono ⟨dist_nonneg,h1⟩ ⟨hr'.1.le,hr1⟩ (mem_closedBall.mp hw)) hm.le)
  have hM' : 0 < 1/M := div_pos zero_lt_one (zero_lt_one.trans_le hM)
  refine tendsto_atTop_mono' _ ?_ ((hs.osgood_tendsto hd hr.1 hr.2).const_mul_atTop hM')
  filter_upwards [Ioo_mem_nhdsGT (hs.primitive_pos hr.1 hr.2)] with ε he
  exact (hs.profile_bound hr.1 hr.2 hM he.1 he.2).trans
    (polar_cost hk hh hs hr hK hM hosc hit he.1)

theorem maximum_principle (hf : Controlled Ω f σ) (hs : Modulus σ) (hd : osgood σ = ⊤)
    (hu : Dominated Ω f u) (hl : ∀ w ∈ Ω, IsLocalMax f w → u w ≤ b)
    (hx : x ∈ Ω) (hp : 0 < f x) : u x ≤ b := by
  by_contra! hn
  let a := f x / 2
  have ha : 0 < a := by unfold a;positivity
  have h₀ : a < f x := by unfold a;linarith
  let μ := (volume.restrict (core Ω f a)).map u
  haveI : IsFiniteMeasure (volume.restrict (core Ω f a)) :=
    isFiniteMeasure_restrict.mpr (hf.compact a ha).measure_lt_top.ne
  haveI : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  have hsub : Ioo b (u x) ⊆ exceptional μ := by
    intro t ht
    obtain ⟨z,H⟩ := get_front hf.toRegion hu (hf.compact a ha) hx h₀ ht.2.le
    exact H.exceptional_cost hf hs hd hu hl ha ht.1 ht.2
  have he := measure_mono_null hsub (exceptional_null μ)
  rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at he
  linarith

theorem no_extra (hf : Controlled Ω f σ) (hs : Modulus σ) (hd : osgood σ = ⊤)
    (hP : P ∈ Ω) (hQ : Q ∈ Ω)
    (hl : ∀ w ∈ Ω, IsLocalMax f w → w = P ∨ w = Q)
    (hx : x ∈ Ω) (hp : 0 < f x) : effort Ω f P Q x = 0 := by
  apply le_antisymm _ (effort_nonneg ..)
  refine maximum_principle hf hs hd (hf.toRegion.effort_bound hP hQ) ?_ hx hp
  intro w hw h
  rcases hl w hw h with rfl|rfl
  · exact (effort_at f hP hQ).1.le
  exact (effort_at f hP hQ).2.le

/-- A connected set of high ground between the summits suffices.
It need not contain any path at all. The new walk may leave that set. -/
theorem escape (hf : Controlled Ω f σ) (hs : Modulus σ) (hd : osgood σ = ⊤)
    (hl : ∀ w ∈ Ω, IsLocalMax f w → w = P ∨ w = Q)
    {K : Set ℂ} (hc : IsPreconnected K) (hP : P ∈ K) (hQ : Q ∈ K) (hi : K ⊆ Ω)
    (ha : 0 < a) (hh : ∀ w ∈ K, a ≤ f w) {L : ℝ} (he : f P - a < L) :
    ∃ d < L, Nonempty (Trail Ω f P Q d) := by
  have hp := hi hP
  have hq := hi hQ
  have h₁ := hf.toRegion.to_peak hp
  have h₂ := hf.toRegion.to_peak hq
  let g := fun w => toPeak Ω f P w - toPeak Ω f Q w
  have hcont : ContinuousOn g K := ((h₁.continuous hf.toRegion).sub
    (h₂.continuous hf.toRegion)).mono hi
  have h0 : (0:ℝ) ∈ Icc (g P) (g Q) := by
    unfold g;rw [toPeak_self f hp,toPeak_self f hq]
    exact ⟨sub_nonpos.mpr (toPeak_nonneg ..),sub_nonneg.mpr (toPeak_nonneg ..)⟩
  obtain ⟨w,hw,hg⟩ := hc.intermediate_value hP hQ hcont h0
  have hu := no_extra hf hs hd hp hq hl (hi hw) (ha.trans_le (hh w hw))
  have heq : toPeak Ω f P w = toPeak Ω f Q w := sub_eq_zero.mp hg
  rw [effort,heq,min_self] at hu
  let ε := (L-(f P-a))/2
  have hε : 0 < ε := div_pos (sub_pos.mpr he) (by norm_num)
  obtain ⟨d,hd',⟨T⟩⟩ := hf.toRegion.nearly (hi hw) hp ((heq.trans hu).trans_lt hε)
  obtain ⟨e,he',⟨S⟩⟩ := hf.toRegion.nearly (hi hw) hq (hu.trans_lt hε)
  refine ⟨_,?_,⟨T.reverse.join S⟩⟩
  unfold ε at *
  linarith [hh w hw]

end Water.Down
