import MountainPasses.Ridge.Weights.Budget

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

abbrev Stage (n : ℕ) := (Fin n → ℝ) × ℂ

def evalF (m : Plan w b) (q : Stage n) := m.F q.2
def pairF (m : Plan w b) (q : Stage n) := (q.1,m.F q.2)
def raiseF (m : Plan w b) (q : Stage n) := liftH b q.1 (m.F q.2)

theorem evalF_sm (hz : ∀ j : Fin n, z ≠ gap j) (p : Fin n → ℝ) :
    ContDiffAt ℝ ∞ (evalF m) (p,z) := (m.smooth hz).comp (p,z) contDiffAt_snd

theorem pairF_sm (hz : ∀ j : Fin n, z ≠ gap j) (p : Fin n → ℝ) :
    ContDiffAt ℝ ∞ (pairF m) (p,z) := contDiffAt_fst.prodMk (evalF_sm hz p)

theorem raiseF_sm (hz : ∀ j : Fin n, z ≠ gap j) (p : Fin n → ℝ) :
    ContDiffAt ℝ ∞ (raiseF m) (p,z) :=
  (liftH_sm b).contDiffAt.comp (f := pairF m) (p,z) (pairF_sm (m := m) hz p)

theorem share_sm (hb : Frame b) (hu : Shares u) (hp : p ∈ chamber b)
    (hz : ∀ j : Fin n, z ≠ gap j) (ht : start ≤ m.F z) (i : Fin (n+1)) :
    ContDiffAt ℝ ∞ (u i ∘ raiseF m) (p,z) := by
  have h₀ := start_pos.trans_le ht
  have hm : raiseF m ⁻¹' Icc 0 1 ∈ 𝓝 (p,z) := by
    have hc : Continuous (evalF m) := m.cont.comp continuous_snd
    have he : ∀ᶠ q in 𝓝 (p,z), 0 < evalF m q := hc.continuousAt (Ioi_mem_nhds h₀)
    have hp' : ∀ᶠ q : Stage n in 𝓝 (p,z), q.1 ∈ chamber b :=
      continuous_fst.continuousAt ((chamber_open b).mem_nhds hp)
    exact (he.and hp').mono fun q h => Knot.mem hb h.2 ⟨h.1.le,m.top _⟩
  exact ((hu.smooth i (raiseF m (p,z)) (Knot.mem hb hp ⟨h₀.le,m.top _⟩)).comp (p,z)
    (raiseF_sm (m := m) hz p).contDiffWithinAt (mapsTo_preimage _ _)).contDiffAt hm

theorem blendF_sm (m : Plan w b) (z : ℂ) : ContDiffAt ℝ ∞ (blend ∘ m.F) z := by
  by_cases h : ∀ j : Fin n, z ≠ gap j
  · exact blend_sm.contDiffAt.comp _ (m.smooth h)
  push_neg at h
  obtain ⟨j,rfl⟩ := h
  have hj : stop < m.F (gap j) := by
    rw [m.gap_value]
    exact lt_trans (by norm_num [stop,base]) (m.low j).1
  have he : ∀ᶠ t in 𝓝 (gap j : ℂ), stop < m.F t := m.cont.continuousAt (Ioi_mem_nhds hj)
  exact (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq (he.mono fun _ ht => blend_one ht.le)

namespace Recipe
variable (r : Recipe m u)

theorem residual_sm (hp : p ∈ chamber b) (hz : ∀ j : Fin n, z ≠ gap j)
    (ht : start ≤ m.F z) (i : Fin (n+1)) :
    ContDiffAt ℝ ∞ (fun q : Stage n => r.residual q.1 i (m.F q.2)) (p,z) := by
  have hs := (speed_sm b).contDiffAt.comp (f := pairF m) (p,z) (pairF_sm (m := m) hz p)
  have ha := share_sm r.frame r.shares hp hz ht i
  have hd := (r.ground.den_sm i).contDiffAt.comp (p,z) (evalF_sm (m := m) hz p)
  have he := ((r.extra i).den_sm i).contDiffAt.comp (p,z) (evalF_sm (m := m) hz p)
  have hl := ((slope_sm b).comp (contDiff_fst (F := ℂ))).contDiffAt (x := (p,z))
  exact (((contDiffAt_const.mul ha).mul hs).sub ((contDiffAt_const.mul hl).mul hd)).div he
    (r.full i _ ⟨ht,m.top _⟩).ne'

theorem pay_base_sm (p : Fin n → ℝ) (z : ℂ) :
    ContDiffAt ℝ ∞ (fun q : Stage n => r.ground.wt q.2 * (r.d * slope b q.1)) (p,z) :=
  (r.ground.smooth.comp contDiff_snd).contDiffAt.mul
    (contDiffAt_const.mul ((slope_sm b).comp contDiff_fst).contDiffAt)

theorem raw_sm (hp : p ∈ chamber b) (ht : start ≤ m.F z) :
    ContDiffAt ℝ ∞ (Function.uncurry r.raw) (p,z) := by
  by_cases h : ∀ j : Fin n, z ≠ gap j
  · refine (r.pay_base_sm p z).add (ContDiffAt.sum (f := fun i (q : Stage n) =>
      (r.extra i).wt q.2 * r.residual q.1 i (m.F q.2)) ?_)
    exact fun i _ => ((r.extra i).smooth.comp contDiff_snd).contDiffAt.mul
      (r.residual_sm hp h ht i)
  push_neg at h
  obtain ⟨j,rfl⟩ := h
  apply (r.pay_base_sm p (gap j)).congr_of_eventuallyEq
  have he : ∀ᶠ y in 𝓝 (gap j:ℂ), ∀ i, (r.extra i).wt y = 0 :=
    eventually_all.mpr fun i => r.off i _ (fun h => ridge_gap h j (Complex.ofReal_re _))
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds he] with q hq
  change ∀ i, (r.extra i).wt q.2 = 0 at hq
  simp [Function.uncurry,raw,hq]

theorem fund_sm : SmoothAtAll (chamber b) r.fund := by
  intro p hp z
  rcases lt_or_ge (m.F z) start with h|h
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    have he' : ∀ᶠ y in 𝓝 z, m.F y < start := m.cont.continuousAt (Iio_mem_nhds h)
    have he : ∀ᶠ q in 𝓝 (p,z), m.F q.2 < start := (continuous_snd.tendsto (p,z)).eventually he'
    exact he.mono fun q hq => r.fund_low (z := q.2) q.1 hq.le
  exact (r.raw_sm hp h).mul ((blendF_sm m z).comp (f := Prod.snd) (p,z) contDiffAt_snd)

theorem pool_sm : SmoothAtAll (chamber b) r.pool := by
  intro p hp z
  have h : ContDiff ℝ ∞ (fun q : Stage n => (q.1,conj q.2)) :=
    contDiff_fst.prodMk (Complex.conjCLE.contDiff.comp contDiff_snd)
  exact ((r.fund_sm p hp z).add ((r.fund_sm p hp (conj z)).comp (f := fun q : Stage n => (q.1,conj q.2)) (p,z) h.contDiffAt)).mul
    contDiffAt_const

theorem coast_sm (m : Plan w b) : SmoothAtAll (chamber b) (coast (m := m)) :=
  fun p _ z => ((background_sm b).comp contDiff_fst).contDiffAt.mul
    (contDiffAt_const.sub ((blendF_sm m z).comp (f := Prod.snd) (p,z) contDiffAt_snd))

theorem pay_sm : SmoothAtAll (chamber b) r.pay :=
  fun p hp z => (coast_sm m p hp z).add (r.pool_sm p hp z)

end Recipe
end MountainPasses.Ridge
