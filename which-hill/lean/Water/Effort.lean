import Water.Leg

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal
namespace Water.Down
open MountainPasses

/-! Remaining descent to a target. Its increments along a line are
bounded by the derivative of the terrain. It need not be differentiable. -/

def toPeak (Ω : Set ℂ) (f : ℂ → ℝ) (P x : ℂ) := sInf (costs Ω f x P)
def effort (Ω : Set ℂ) (f : ℂ → ℝ) (P Q x : ℂ) :=
  min (toPeak Ω f P x) (toPeak Ω f Q x)

structure Region (Ω : Set ℂ) (f : ℂ → ℝ) : Prop where
  opened : IsOpen Ω
  convex : Convex ℝ Ω
  smooth : ContDiffOn ℝ 1 f Ω

def Dominated (Ω : Set ℂ) (f u : ℂ → ℝ) :=
  ∀ ⦃x y : ℂ⦄ ⦃d : ℝ⦄, Trail Ω f x y d → u x ≤ d + u y

variable {Ω S : Set ℂ} {f u v : ℂ → ℝ} {P Q x y : ℂ} {c d L : ℝ}

theorem toPeak_nonneg (Ω : Set ℂ) (f : ℂ → ℝ) (P x : ℂ) : 0 ≤ toPeak Ω f P x :=
  Real.sInf_nonneg fun _ h => h.elim fun T => T.amount.1

theorem toPeak_le (T : Trail Ω f x P d) : toPeak Ω f P x ≤ d :=
  csInf_le bounded_cost ⟨T⟩

theorem toPeak_self (f : ℂ → ℝ) (h : P ∈ Ω) : toPeak Ω f P P = 0 :=
  (toPeak_le (still f h)).antisymm (toPeak_nonneg ..)

theorem effort_nonneg (Ω : Set ℂ) (f : ℂ → ℝ) (P Q x : ℂ) : 0 ≤ effort Ω f P Q x :=
  le_min (toPeak_nonneg ..) (toPeak_nonneg ..)

theorem effort_at (f : ℂ → ℝ) (hP : P ∈ Ω) (hQ : Q ∈ Ω) :
    effort Ω f P Q P = 0 ∧ effort Ω f P Q Q = 0 :=
  ⟨((min_le_left ..).trans_eq (toPeak_self f hP)).antisymm (effort_nonneg ..),
    ((min_le_right ..).trans_eq (toPeak_self f hQ)).antisymm (effort_nonneg ..)⟩

theorem Trail.from_mem (T : Trail Ω f x y d) : x ∈ Ω := T.start ▸ T.stays 0 begin_mem
theorem Trail.to_mem (T : Trail Ω f x y d) : y ∈ Ω := T.finish ▸ T.stays 1 end_mem

theorem Region.connect (h : Region Ω f) (hx : x ∈ Ω) (hy : y ∈ Ω) :
    (costs Ω f x y).Nonempty := exists_cost h.opened h.convex h.smooth hx hy

theorem Region.nearly (h : Region Ω f) (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hd : toPeak Ω f y x < d) : ∃ c < d, Nonempty (Trail Ω f x y c) := by
  obtain ⟨c,hc,he⟩ := exists_lt_of_csInf_lt (h.connect hx hy) hd
  exact ⟨c,he,hc⟩

theorem Region.to_peak (h : Region Ω f) (hP : P ∈ Ω) : Dominated Ω f (toPeak Ω f P) := by
  intro x y d T
  rw [add_comm,← sub_le_iff_le_add]
  apply le_csInf (h.connect T.to_mem hP)
  rintro e ⟨S⟩
  linarith only [toPeak_le (T.join S)]

theorem Region.effort_bound (h : Region Ω f) (hP : P ∈ Ω) (hQ : Q ∈ Ω) :
    Dominated Ω f (effort Ω f P Q) := by
  intro x y d T
  rw [effort,effort,← min_add_add_left]
  exact min_le_min (h.to_peak hP T) (h.to_peak hQ T)

theorem Region.diff (h : Region Ω f) (hx : x ∈ Ω) : DifferentiableAt ℝ f x :=
  (h.smooth.differentiableOn le_rfl).differentiableAt (h.opened.mem_nhds hx)

theorem Dominated.osc (hu : Dominated Ω f u) (h : Region Ω f)
    (hs : Convex ℝ S) (hi : S ⊆ Ω) (hx : x ∈ S) (hy : y ∈ S)
    (hl : 0 ≤ L) (hb : ∀ z ∈ S, ‖fderiv ℝ f z‖ ≤ L) :
    |u x-u y| ≤ L * dist x y := by
  have one {p q : ℂ} (hp : p ∈ S) (hq : q ∈ S) : u p ≤ L * dist p q + u q := by
    have hh := hs.segment_subset hp hq
    exact hu (linear (hh.trans hi) hl (fun _ hz => h.diff (hi (hh hz)))
      (fun _ hz => hb _ (hh hz)))
  have hh := one hy hx
  rw [dist_comm] at hh
  exact abs_le.mpr ⟨by linarith only [hh],sub_le_iff_le_add.mpr (one hx hy)⟩

theorem Dominated.continuous (hu : Dominated Ω f u) (h : Region Ω f) : ContinuousOn u Ω := by
  apply h.opened.continuousOn_iff.mpr
  intro x hx
  let L := ‖fderiv ℝ f x‖ + 1
  have hl : 0 < L := by unfold L;positivity
  have hg := (h.smooth.continuousOn_fderiv_of_isOpen h.opened le_rfl).continuousAt
    (h.opened.mem_nhds hx)
  have hs : ∀ᶠ z in 𝓝 x, z ∈ Ω ∧ ‖fderiv ℝ f z‖ < L :=
    (eventually_mem_set.mpr (h.opened.mem_nhds hx)).and
      (hg.norm.eventually (gt_mem_nhds (show ‖fderiv ℝ f x‖ < L by unfold L;linarith)))
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp hs
  apply Metric.continuousAt_iff.mpr
  intro ε he
  refine ⟨min r (ε/L),lt_min hr (div_pos he hl),?_⟩
  intro y hy
  rw [Real.dist_eq]
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hy
  exact (hu.osc h (convex_ball x r) (fun _ ht => (hh ht).1) ha (mem_ball_self hr)
    hl.le (fun _ ht => (hh ht).2.le)).trans_lt (by rw [mul_comm];exact (lt_div_iff₀ hl).mp hb)

end Water.Down
