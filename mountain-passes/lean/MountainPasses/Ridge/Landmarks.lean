import MountainPasses.Ridge.Assembly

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

variable {A : Set ℂ} {B : Finset (Fin (n+1))}

variable {s : Mark n → ℂ}

/-- A saddle chart changes domain coordinates only. A global
homeomorphism is supplied, with the identity of heights needed locally. -/
def SaddleAt (f : ℂ → ℝ) (a : ℂ) (h : ℝ) : Prop :=
  ∃ e : ℂ ≃ₜ ℂ, e a = 0 ∧
    ∀ᶠ z in 𝓝 a, f z = h + ((e z).re^2 - (e z).im^2)

def SummitAt (f : ℂ → ℝ) (a : ℂ) : Prop :=
  f a = 1 ∧ ∀ᶠ z in 𝓝[≠] a, f z < f a

theorem critical_precomp {F G : ℂ → ℝ} {T : ℂ → ℂ}
    (h : G = F ∘ T) (hf : DifferentiableAt ℝ F (T z)) (ht : DifferentiableAt ℝ T z)
    (hz : fderiv ℝ F (T z) = 0) : fderiv ℝ G z = 0 := by
  rw [h,fderiv_comp z hf ht,hz,ContinuousLinearMap.zero_comp]

theorem critical_height (m : Plan w b) (hb : Frame b) (hp : p ∈ chamber b) (z : ℂ) :
    fderiv ℝ (liftH b p ∘ m.F) z = 0 ↔ ∃ v : Mark n, z = mark v := by
  rw [((dh b p (m.F z)).comp_hasFDerivAt z (m.controlled z).d.hasFDerivAt).fderiv,
    smul_eq_zero,or_iff_right (speed_pos hb hp _).ne',m.critical]

theorem scale_quad (c : ℝ) (z : ℂ) :
    Sector.quad (c • z) = c^2 * Sector.quad z := by
  simp only [Sector.quad,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

namespace Assembly
variable (d : Assembly w b s u)

theorem critical (hp : p ∈ chamber b) (z : ℂ) :
    fderiv ℝ (d.land p) z = 0 ↔ ∃ v : Mark n, z = s v := by
  let F := liftH b p ∘ d.model.F
  have hf (y : ℂ) : DifferentiableAt ℝ F y :=
    (dh b p _).differentiableAt.comp y (d.model.controlled y).d
  constructor
  · intro hz
    have he : F = d.land p ∘ d.motion.T p := funext fun y => (d.transports hp y).symm
    have hc : fderiv ℝ F (d.motion.S p z) = 0 := by
      apply critical_precomp he ((d.c1 hp).differentiable le_rfl _)
        ((d.motion.smooth.slice hp).differentiable (by simp) _)
      rwa [d.motion.right p hp]
    obtain ⟨v,hv⟩ := (critical_height d.model d.budget.frame hp _).mp hc
    exact ⟨v,by rw [← d.motion.right p hp z,hv,d.forward hp]⟩
  rintro ⟨v,rfl⟩
  apply critical_precomp (T := d.motion.S p) (F := F) rfl (hf _)
    ((d.motion.back.slice hp).differentiable (by simp) _)
  exact (critical_height d.model d.budget.frame hp _).mpr ⟨v,d.inverse hp v⟩

theorem top (hp : p ∈ chamber b) (z : ℂ) : d.land p z ≤ 1 :=
  ((strict d.budget.frame hp).monotone (d.model.top _)).trans_eq (Knot.one d.budget.frame p)

theorem top_iff (hp : p ∈ chamber b) (z : ℂ) :
    d.land p z = 1 ↔ ∃ i : Fin (n+1), z = s (.inl i) := by
  constructor
  · intro h
    have he := (strict d.budget.frame hp).injective
      (show liftH b p (d.model.F (d.motion.S p z)) = liftH b p 1 from
        h.trans (Knot.one d.budget.frame p).symm)
    obtain ⟨i,hi⟩ := (d.model.top_iff _).mp he
    refine ⟨i,?_⟩
    rw [← d.forward hp,← d.motion.right p hp z,hi];rfl
  rintro ⟨i,rfl⟩
  exact d.peak hp i

theorem summit (hp : p ∈ chamber b) (i : Fin (n+1)) : SummitAt (d.land p) (s (.inl i)) := by
  refine ⟨d.peak hp i,?_⟩
  have hh : ∀ᶠ z in 𝓝[≠] s (.inl i), ∀ j : Fin (n+1), z ≠ s (.inl j) := by
    refine eventually_all.mpr fun j => ?_
    by_cases h : s (.inl i) = s (.inl j)
    · rw [← h]
      exact self_mem_nhdsWithin
    exact (eventually_ne_nhds h).filter_mono nhdsWithin_le_nhds
  filter_upwards [hh] with z hz
  rw [d.peak hp]
  exact (d.top hp z).lt_of_ne (mt (d.top_iff hp z).mp (not_exists.mpr hz))

theorem saddle_chart (hp : p ∈ chamber b) (j : Fin n) : SaddleAt (d.land p) (s (.inr j)) (p j) := by
  let c := slope b p * base
  have hc : 0 < c := mul_pos (slope_pos d.budget.frame hp) base_pos
  let e := (d.motion.homeo hp).symm.trans d.model.warp
  have he : e (s (.inr j)) = (gap j:ℂ) := by
    change d.model.warp (d.motion.S p (s (.inr j))) = _
    rw [d.inverse hp];exact d.model.warp_gap j
  let a : ℂ ≃ₜ ℂ := (Homeomorph.subRight (gap j:ℂ)).trans
    (Homeomorph.smulOfNeZero (√c) (sqrt_pos_of_pos hc).ne')
  have ha (y : ℂ) : a y = √c • (y-(gap j:ℂ)) := rfl
  refine ⟨e.trans a,by rw [Homeomorph.trans_apply,he,ha,sub_self,smul_zero],?_⟩
  have ht : Tendsto e (𝓝 (s (.inr j))) (𝓝 (gap j:ℂ)) := he ▸ e.continuous.tendsto _
  have hg : blank b (e (s (.inr j))) = b j := by
    rw [he]
    simpa only [Plan.F,d.model.warp_gap] using d.model.gap_value j
  have hb : Tendsto (blank b ∘ e) (𝓝 (s (.inr j))) (𝓝 (b j)) := by
    rw [← hg]
    exact ((blank_sm b).continuous.comp e.continuous).tendsto _
  have hv : ∀ᶠ y in 𝓝 (b j), liftH b p y = p j + slope b p*(y-b j) :=
    Knot.affine d.budget.frame p (some j)
  have hr := d.model.room.pos
  filter_upwards [ht (ball_mem_nhds _ (show 0 < 3*d.model.r by linarith)),hb.eventually hv] with z hz hz'
  change liftH b p (blank b (e z)) = p j + Sector.quad (a (e z))
  change liftH b p (blank b (e z)) = _ at hz'
  rw [hz',Function.comp_apply,d.model.room.localForm j _ hz,ha,scale_quad,sq_sqrt hc.le]
  unfold c
  ring

end Assembly
end MountainPasses.Ridge
