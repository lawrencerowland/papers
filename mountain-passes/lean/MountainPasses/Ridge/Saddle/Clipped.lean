import MountainPasses.Ridge.Saddle.Level

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff
namespace MountainPasses.Ridge.Sector

variable {v t h : ℝ} {f : ℝ → ℝ}

def reach (f : ℝ → ℝ) (h r : ℝ) := 9-8*h/f r
def filled (f : ℝ → ℝ) (h R v : ℝ) := Q f h (min v (reach f h R))
def sectorMass (f : ℝ → ℝ) (h r : ℝ) := 8*h*(2*J f r-r^2/f r)

variable {R r : ℝ} (g : FiniteScale f)
include g

theorem reach_lt (hh : 0 < h) (hr : 0 < r) : reach f h r < 9 :=
  sub_lt_self _ (div_pos (by positivity) (g.pos hr))

theorem reach_ge (hr : 0 < r) (hhr : h ≤ f r) : 1 ≤ reach f h r := by
  unfold reach
  rw [le_sub_comm,div_le_iff₀ (g.pos hr)]
  linarith

theorem reach_Q (hh : 0 < h) (hr : 0 < r) (hhr : h ≤ f r) :
    Q f h (reach f h r) = r^2 := by
  rw [at_seam (show 31/32 ≤ reach f h r by linarith [reach_ge g hr hhr])]
  have hp := g.pos hr
  have he : h / tau (1-reach f h r) = f r := by
    have et : tau (1-reach f h r) = h/f r := by unfold tau reach; ring
    rw [et]
    field_simp
  rw [he,A,g.left hr]

theorem filled_cont (hh : 0 < h) (hR : 0 < R) : Continuous (filled f h R) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  have ht : min v (reach f h R) < 9 := lt_of_le_of_lt (min_le_right _ _) (reach_lt g hh hR)
  exact (Q_sm g hh ht).continuousAt.comp
    (f := fun x => (h,min x (reach f h R)))
    (continuousAt_const.prodMk_nhds (continuousAt_id.min continuousAt_const))

theorem filled_pos (hh : 0 < h) (hR : 0 < R) (v) : 0 < filled f h R v :=
  Q_pos g hh (lt_of_le_of_lt (min_le_right _ _) (reach_lt g hh hR))

theorem reach_d (h : ℝ) (hr : 0 < r) :
    HasDerivAt (reach f h) (8*h*deriv f r/(f r)^2) r := by
  convert (((hasDerivAt_const r (8*h)).fun_div (g.d hr) (g.pos hr).ne').const_sub 9)
    using 1
  ring

theorem mass_d (h : ℝ) (hr : 0 < r) :
    HasDerivAt (sectorMass f h) (r^2*(8*h*deriv f r/(f r)^2)) r := by
  have hp := g.pos hr
  have hs : HasDerivAt (fun x : ℝ => x^2) (2*r) r := by
    simpa using (hasDerivAt_id' r).pow 2
  convert (((g.J_deriv hr).const_mul 2).sub (hs.fun_div (g.d hr) hp.ne')).const_mul (8*h)
    using 1
  field_simp
  ring

theorem flank_integral (hh : 0 < h) (hR : 0 < R) (hhr : h ≤ f R) :
    (∫ v in (1:ℝ)..reach f h R, Q f h v) = sectorMass f h R - sectorMass f h (inverse f h) := by
  let a := inverse f h
  have ha : 0 < a := g.inv_pos hh
  have he : f a = h := g.right hh
  have haR : a ≤ R := (g.strict.le_iff_le ha hR).mp (he.trans_le hhr)
  have h1 : reach f h a = 1 := by rw [reach,he];field_simp;ring
  let L := fun r => 8*h*deriv f r/(f r)^2
  have hl (r) (hr : r ∈ uIcc a R) : 0 < r ∧ h ≤ f r := by
    rw [uIcc_of_le haR] at hr
    have hr' := ha.trans_le hr.1
    exact ⟨hr', he.symm.trans_le (g.strict.monotoneOn ha hr' hr.1)⟩
  have hL : ContinuousOn L (uIcc a R) := by
    intro r hr
    have hp := (hl r hr).1
    exact ((continuousAt_const.mul (g.dsmooth hp).continuousAt).div
      ((g.smooth hp).continuousAt.pow 2) (pow_ne_zero _ (g.pos hp).ne')).continuousWithinAt
  have hQ : ContinuousOn (Q f h) (reach f h '' uIcc a R) := by
    rintro _ ⟨r,hr,rfl⟩
    have ht := reach_lt g hh (hl r hr).1
    exact ((Q_sm g hh ht).comp (f := fun v => (h,v))
      (reach f h r) (contDiffAt_const.prodMk contDiffAt_id)).continuousAt.continuousWithinAt
  have sub := intervalIntegral.integral_comp_mul_deriv' (f := reach f h) (g := Q f h)
    (fun r hr => reach_d g h (hl r hr).1) hL hQ
  rw [h1] at sub
  rw [← sub]
  have hInt : IntervalIntegrable (fun r : ℝ => r^2 * L r) volume a R :=
    (continuousOn_id.pow 2 |>.mul hL).intervalIntegrable
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := sectorMass f h) (fun r hr => mass_d g h (hl r hr).1) hInt]
  apply intervalIntegral.integral_congr
  intro r hr
  exact congrArg (· * L r) (reach_Q g hh (hl r hr).1 (hl r hr).2)

theorem filled_integral (hh : 0 < h) (hR : 0 < R) (hhr : h ≤ f R) :
    (∫ v in (0:ℝ)..9, filled f h R v) = 16*h*J f R := by
  have hc := filled_cont g hh hR
  let L := reach f h R
  have h1 : 1 ≤ L := reach_ge g hR hhr
  have h9 : L < 9 := reach_lt g hh hR
  have he : EqOn (filled f h R) (Q f h) (Iic L) := by
    intro v hv
    rw [filled,min_eq_left (show v ≤ reach f h R from hv)]
  have ht : EqOn (filled f h R) (fun _ => R^2) (Ici L) := by
    intro v hv
    rw [filled,min_eq_right (show reach f h R ≤ v from hv),reach_Q g hh hR hhr]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ L)
    (hc.intervalIntegrable L _),← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 L)]
  have h01 : uIcc 0 1 ⊆ Iic L := by
    rw [uIcc_of_le zero_le_one]
    exact fun _ hx => hx.2.trans h1
  have h1L : uIcc 1 L ⊆ Iic L := by rw [uIcc_of_le h1];exact Icc_subset_Iic_self
  have hL9 : uIcc L 9 ⊆ Ici L := by rw [uIcc_of_le h9.le];exact Icc_subset_Ici_self
  rw [intervalIntegral.integral_congr (he.mono h01),intervalIntegral.integral_congr (he.mono h1L),
    intervalIntegral.integral_congr (ht.mono hL9),intervalIntegral.integral_const,smul_eq_mul,
    equation_four g hh,flank_integral g hh hR hhr]
  have hp := g.pos hR
  unfold L B A sectorMass reach
  rw [g.right hh]
  field_simp
  ring

end MountainPasses.Ridge.Sector
