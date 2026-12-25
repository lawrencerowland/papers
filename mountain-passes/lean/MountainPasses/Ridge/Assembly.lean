import MountainPasses.Ridge.Weights.WeightLaw
import MountainPasses.Ridge.Area.Sites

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

/-- Distinct named positions, including those of all the internal nodes. -/
structure Sites (s : Mark n → ℂ) : Prop where
  inj : Function.Injective s
  inner : ∀ v, s v ∈ inside

structure Assembly (w : ℝ → ℝ) (b : Fin n → ℝ) (s : Mark n → ℂ)
    (u : Fin (n+1) → ℝ → ℝ) where
  model : Plan w b
  budget : Recipe model u
  move : Relocation
  place : ∀ v, move.e (mark v) = s v

theorem assemble (hw : Modulus w) (hf : osgood w ≠ ⊤) (hb : Frame b)
    (hs : Sites s) (hu : Shares u) : Nonempty (Assembly w b s u) := by
  obtain ⟨m⟩ := plan_exists hw hf hb.bounds
  obtain ⟨r⟩ := recipe m hb hu
  have hm (v : Mark n) : mark v ∈ inside := by
    rw [inside,mem_ball,dist_zero_right];linarith [mark_small v]
  obtain ⟨f,he⟩ := Relocation.finite_sites Finset.univ mark s hm hs.inner mark_inj hs.inj
  exact ⟨m,r,f,fun v => he v (Finset.mem_univ _)⟩

namespace Assembly
variable (d : Assembly w b s u)

def motion : Motion (chamber b) d.budget.pay ordinary :=
  d.budget.normalized.flatten.trans (d.move.motion (chamber b))

/-- Pull heights back from model coordinates by the inverse of the
area transport. The prescribed sites do not move with the parameter. -/
def land (p : Fin n → ℝ) (z : ℂ) := liftH b p (d.model.F (d.motion.S p z))

theorem transports (hp : p ∈ chamber b) (z : ℂ) :
    d.land p (d.motion.T p z) = liftH b p (d.model.F z) := by
  rw [land,d.motion.left p hp]

theorem forward (hp : p ∈ chamber b) (v : Mark n) : d.motion.T p (mark v) = s v := by
  have he : |loc n (index v)| ≤ 1/4 := (loc_small (index_le v)).le.trans (by norm_num)
  change d.move.e (d.budget.normalized.flatten.T p (loc n (index v))) = _
  rw [d.budget.normalized.fixed hp he]
  exact d.place v

theorem inverse (hp : p ∈ chamber b) (v : Mark n) : d.motion.S p (s v) = mark v := by
  rw [← d.forward hp v,d.motion.left p hp]

theorem peak (hp : p ∈ chamber b) (i : Fin (n+1)) : d.land p (s (.inl i)) = 1 := by
  rw [land,d.inverse hp]
  exact (congrArg (liftH b p) (d.model.peak_value i)).trans (Knot.one d.budget.frame p)

theorem saddle (hp : p ∈ chamber b) (j : Fin n) : d.land p (s (.inr j)) = p j := by
  rw [land,d.inverse hp]
  exact (congrArg (liftH b p) (d.model.gap_value j)).trans (knot d.budget.frame p j)

theorem range (hp : p ∈ chamber b) (hz : z ∈ disc) : d.land p z ∈ Icc (0:ℝ) 1 :=
  Knot.mem d.budget.frame hp ⟨(d.model.nonnegative _).mpr
    ((d.motion.symm.preserves p hp z).mpr hz),d.model.top _⟩

theorem joint (hp : p ∈ chamber b) (z : ℂ) :
    Controlled w (Function.uncurry d.land) (p,z) := by
  have ht := Controlled.smooth d.model.hw (d.motion.back p hp z)
  have hf := Controlled.comp d.model.hw (g := d.model.F) (d.model.controlled _) ht
  have hq : Controlled w Prod.fst (p,z) := Controlled.smooth d.model.hw contDiffAt_fst
  exact Controlled.comp d.model.hw (g := Function.uncurry (liftH b))
    (f := fun q : Stage n => (q.1,d.model.F (d.motion.S q.1 q.2)))
    (Controlled.smooth d.model.hw (liftH_sm b).contDiffAt) (hq.prodMk hf)

theorem varies : Varies w (chamber b) d.land :=
  Controlled.varies d.model.hw (chamber_open b) fun _ hp z _ => d.joint hp z

theorem c1 (hp : p ∈ chamber b) : ContDiff ℝ 1 (d.land p) :=
  contDiff_iff_contDiffAt.mpr fun z =>
    (d.joint hp z).c1.comp (f := fun y : ℂ => (p,y)) z (contDiffAt_const.prodMk contDiffAt_id)

theorem regular (hp : p ∈ chamber b) : Regular w (d.land p) := by
  obtain ⟨K,_,hK⟩ := d.varies.modulus p hp
  exact ⟨(d.c1 hp).continuous.continuousOn,(d.c1 hp).contDiffOn,K,fun x hx y hy =>
    hK.self_of_nhdsWithin hp x (inside_subset hx) y (inside_subset hy)⟩

theorem smooth (hp : p ∈ chamber b) (hz : ∀ j, z ≠ s (.inr j)) :
    ContDiffAt ℝ ∞ (d.land p) z := by
  have he : ∀ j : Fin n, d.motion.S p z ≠ Ridge.gap j := by
    intro j h
    apply hz j
    rw [← d.forward hp,← d.motion.right p hp z,h];rfl
  exact (sm b p).contDiffAt.comp (f := d.model.F ∘ d.motion.S p) z
    ((d.model.smooth he).comp z (d.motion.back.slice hp).contDiffAt)

theorem collar (hp : p ∈ chamber b) :
    ∃ ρ : ℝ, ρ < 1 ∧ ∀ z : ℂ, ρ ≤ ‖z‖ → d.land p z = 1-‖z‖^2 := by
  obtain ⟨r,hr,he⟩ := d.move.symm.collar
  let v := 1-background b p*(1-9/16)
  have hv : v < 1 := sub_lt_self _ (mul_pos (background_pos d.budget.frame hp) (by norm_num))
  refine ⟨max r (√v),max_lt hr (by simpa using Real.sqrt_lt_sqrt (show (0:ℝ) ≤ v by
    unfold v;linarith [background_lt d.budget.frame hp]) hv),fun z hz => ?_⟩
  have hr' : d.move.e.symm z = z := he z (max_le_iff.mp hz).1
  have hs : v ≤ ‖z‖^2 := (Real.sqrt_le_iff.mp (max_le_iff.mp hz).2).2
  change liftH b p (d.model.F (d.budget.normalized.flatten.S p (d.move.e.symm z))) = _
  rw [hr']
  apply d.budget.normalized.boundary hp (liftH b p ∘ d.model.F) _ hs
  intro y hy
  rw [Function.comp_apply,d.model.outside (by linarith : 1/128 ≤ ‖y‖^2),
    below d.budget.frame p (by unfold base; nlinarith [sq_nonneg ‖y‖])]
  unfold background;ring

end Assembly
end MountainPasses.Ridge
