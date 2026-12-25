import MountainPasses.Ridge.Saddle.Rescale
import MountainPasses.Ridge.Saddle.ImplicitJet
import MountainPasses.Ridge.Saddle.Level

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff
namespace MountainPasses.Ridge.Sector

variable {v t h : ℝ} {f : ℝ → ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type}

/-- The angular chart shrinks by this factor. Working with a scaled
difference keeps the two derivatives uniformly bounded at its centre. -/
structure Zoom (a : ι → ℝ) (u : ι → E → ℝ) : Prop where
  pos : ∀ i, 0 < a i
  le : ∀ i, a i ≤ 2
  base : ∀ i, u i 0 ∈ Icc (0:ℝ) 1
  diff : BoundedJets (fun i y => (a i)⁻¹ * (u i y - u i 0))

theorem realBound {x : ι → ℝ} {C : ℝ} (h : ∀ i, x i ∈ Icc (0:ℝ) C) :
    BoundedJets (fun i (_ : E) => x i) :=
  BoundedJets.const (C := C) (fun i => by rw [Real.norm_of_nonneg (h i).1]; exact (h i).2)

namespace Zoom
variable {a : ι → ℝ} {u : ι → E → ℝ}

theorem reindex {κ : Type} (h : Zoom a u) (k : κ → ι) :
    Zoom (fun i => a (k i)) (fun i => u (k i)) :=
  ⟨fun i => h.pos (k i),fun i => h.le (k i),fun i => h.base (k i),h.diff.reindex k⟩

theorem jets (h : Zoom a u) : BoundedJets u := by
  have hp := realBound (E := E) (x := a) (C := 2) (fun i => ⟨(h.pos i).le,h.le i⟩)
  have hb := realBound (E := E) (x := fun i => u i 0) h.base
  apply (hb.add (hp.mul h.diff)).congr
  intro i
  filter_upwards with y
  simp only [← mul_assoc,mul_inv_cancel₀ (h.pos i).ne',one_mul,add_sub_cancel]

theorem lift (h : Zoom a u) {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) :
    BoundedJets (fun i y => (a i)⁻¹ * (k (u i y) - k (u i 0))) := by
  have hc := h.diff.difference (by simp) h.pos h.le isCompact_Icc
    (x := fun i => u i 0) h.base (f := k) (fun _ _ => hk.contDiffAt)
  apply hc.congr
  intro i
  filter_upwards with y
  simp only [smul_eq_mul,← mul_assoc,mul_inv_cancel₀ (h.pos i).ne',one_mul,add_sub_cancel]

theorem scale (h : Zoom a u) {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
    {b : ι → ℝ} (hp : ∀ i, 0 ≤ b i)
    (hs : ∀ i, b i * k (u i 0) ∈ Icc (0:ℝ) 1) (hb : ∀ i, b i*a i ≤ 2) :
    BoundedJets (fun i y => b i*k (u i y)) := by
  have hi := realBound (E := E) (x := fun i => b i*a i) (C := 2)
    (fun i => ⟨mul_nonneg (hp i) (h.pos i).le,hb i⟩)
  have h0 := realBound (E := E) (x := fun i => b i * k (u i 0)) hs
  apply (h0.add (hi.mul (h.lift hk))).congr
  intro i
  filter_upwards with y
  have ha := h.pos i
  field_simp
  ring

theorem complement (h : Zoom a u) : Zoom a (fun i y => 1-u i y) := by
  refine ⟨h.pos,h.le,fun i => ⟨sub_nonneg.mpr (h.base i).2,sub_le_self _ (h.base i).1⟩,
    h.lift (k := fun x => 1-x) (by fun_prop)⟩

theorem travelled (h : Zoom a u) : Zoom a (fun i y => travel (u i y)) := by
  refine ⟨h.pos,h.le,fun i => ⟨travel_nn _,?_⟩,h.lift travel_sm⟩
  have hh := intervalIntegral.integral_mono_on (μ := volume) (h.base i).1
    (ramp_sm.continuous.intervalIntegrable _ _) (intervalIntegrable_const (c := (1:ℝ)))
    (fun t _ => (ramp_range t).2.trans (by norm_num))
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one] at hh
  exact hh.trans (h.base i).2

theorem tau_ratio (h : Zoom a u) :
    BoundedJets (fun i y => tau (u i y) / tau (u i 0)) := by
  have hc := realBound (E := E) (x := fun i => (tau (u i 0))⁻¹) (C := 1) (fun i => by
    have ht : 1 ≤ tau (u i 0) := by unfold tau; linarith [(h.base i).1]
    exact ⟨inv_nonneg.mpr (by linarith),inv_le_one_of_one_le₀ ht⟩)
  simp only [div_eq_mul_inv]
  exact (h.jets.apply tau_sm).mul hc

end Zoom

theorem fourth {x : ℝ} (hx : 0 ≤ x) : (√(√x))^4 = x := by
  rw [show 4 = 2*2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hx]

theorem compare_A (g : FiniteScale f) (hh : 0 < h) (ht : t ∈ Icc (0:ℝ) 1) :
    A f h ≤ 4 * A f (h/tau t) := by
  have hl : 1 ≤ tau t := by unfold tau; linarith [ht.1]
  have hu : tau t ≤ 2 := by unfold tau; linarith [ht.2]
  have hp : 0 < tau t := by linarith
  have hq := div_pos hh hp
  have he := g.A_gauge.quad hq (div_le_self hh.le hl)
  have hh' : A f h ≤ (tau t)^2 * A f (h/tau t) := by
    field_simp at he
    linarith
  exact hh'.trans (mul_le_mul_of_nonneg_right (by nlinarith) (g.A_gauge.pos hq).le)

def stretch (f : ℝ → ℝ) (h t : ℝ) := √(√(edge f h t / A f (h/tau t)))

theorem stretch_control (g : FiniteScale f) (hh : 0 < h) (ht : t ∈ Icc (0:ℝ) 1)
    {a : ℝ} (hs : edge f h t * a^4 ≤ A f h) :
    0 < stretch f h t ∧ stretch f h t * seam t ∈ Icc (0:ℝ) 1 ∧
      stretch f h t * a ≤ 2 ∧ (stretch f h t)^4 = edge f h t / A f (h/tau t) := by
  have ht' : -8 < t := by linarith [ht.1]
  have he := edge_pos g hh ht'
  have hA := g.A_gauge.pos (div_pos hh (tau_pos ht'))
  have hB := g.B_gauge.pos hh
  have h0 := div_pos he hA
  have hb : 0 < stretch f h t := sqrt_pos.mpr (sqrt_pos.mpr h0)
  have hb4 : stretch f h t ^ 4 = edge f h t / A f (h/tau t) := fourth h0.le
  refine ⟨hb,⟨mul_nonneg hb.le (seam_range _).1,?_⟩,?_,hb4⟩
  · have hq := (edge_control g hh ht').1
    have hL := div_nonneg (sub_nonneg.mpr (seam_pow t).2) hB.le
    apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num)
    rw [mul_pow,hb4,one_pow,div_mul_eq_mul_div,edge,inv_mul_eq_div,div_right_comm]
    rw [div_le_iff₀ hq,one_mul]
    linarith
  apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num)
  rw [mul_pow,hb4,div_mul_eq_mul_div,div_le_iff₀ hA]
  linarith [compare_A g hh ht]

end MountainPasses.Ridge.Sector
