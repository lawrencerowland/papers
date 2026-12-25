import MountainPasses.Ridge.Saddle.Balance

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff
namespace MountainPasses.Ridge.Sector

variable {v t h : ℝ} {f : ℝ → ℝ}

theorem inv_power {h l a d : ℝ} (hl : 0 ≤ l) (ha : 0 < a)
    (hd : a ≤ h*d) (hu : h*d ≤ 2*a) :
    l/a ≤ h*(l*d/a^2) ∧ h*(l*d/a^2) ≤ 2*(l/a) := by
  constructor
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_left hd hl]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hu hl]

theorem harmonic_power {a b : ℝ → ℝ} {l : ℝ} (hl : l ∈ Icc (0:ℝ) 1)
    (ha : 0 < a h) (hb : 0 < b h)
    (da : DifferentiableAt ℝ a h) (db : DifferentiableAt ℝ b h)
    (ha1 : a h ≤ h*deriv a h) (ha2 : h*deriv a h ≤ 2*a h)
    (hb1 : b h ≤ h*deriv b h) (hb2 : h*deriv b h ≤ 2*b h) :
    let q := fun x => (l/a x+(1-l)/b x)⁻¹
    q h ≤ h*deriv q h ∧ h*deriv q h ≤ 2*q h := by
  let D := fun x => l/a x + (1-l)/b x
  let e := l*deriv a h/(a h)^2+(1-l)*deriv b h/(b h)^2
  have hD : 0 < D h := (harmonic ha hb hl).1
  have hd : HasDerivAt D (-e) h := by
    convert (((hasDerivAt_const h l).fun_div da.hasDerivAt ha.ne').add
      ((hasDerivAt_const h (1-l)).fun_div db.hasDerivAt hb.ne')) using 1
    unfold e
    ring
  have he : HasDerivAt (fun x => (D x)⁻¹) (e / D h^2) h := by
    simpa [neg_div] using hd.inv hD.ne'
  obtain ⟨hla,hua⟩ := inv_power hl.1 ha ha1 ha2
  obtain ⟨hlb,hub⟩ := inv_power (sub_nonneg.mpr hl.2) hb hb1 hb2
  have hn : D h ≤ h*e := by unfold D e;linarith
  have hu : h*e ≤ 2*D h := by unfold D e;linarith
  change (D h)⁻¹ ≤ h*deriv (fun x => (D x)⁻¹) h ∧ h*deriv (fun x => (D x)⁻¹) h ≤ 2*(D h)⁻¹
  rw [he.deriv]
  constructor <;> field_simp <;> linarith

variable (g : FiniteScale f)
include g

theorem edge_power (hh : 0 < h) (ht : -8 < t) :
    edge f h t ≤ h * deriv (fun x => edge f x t) h ∧
    h * deriv (fun x => edge f x t) h ≤ 2 * edge f h t := by
  have hp := tau_pos ht
  have hq := div_pos hh hp
  have hd := (g.A_gauge.d hq).comp h ((hasDerivAt_id' h).div_const (tau t))
  let a := fun x => A f (x/tau t)
  have he : h * deriv a h = (h/tau t)*deriv (A f) (h/tau t) := by
    unfold a
    erw [hd.deriv]
    ring
  apply harmonic_power (a := a) (b := B f) (seam_pow t) (g.A_gauge.pos hq)
    (g.B_gauge.pos hh) hd.differentiableAt (g.B_gauge.d hh).differentiableAt
    _ _ (g.B_gauge.low hh) (g.B_gauge.high hh)
  · rw [he]; exact g.A_gauge.low hq
  rw [he]; exact g.A_gauge.high hq

omit g in
theorem sum_bound {b d e e' q h r : ℝ} (hbp : 0 < b) (hep : 0 < e) (heb : e ≤ b)
    (hx : e ≤ h*e') (hy : h*e' ≤ 2*e) (hlo : b ≤ h*d) (hhi : h*d ≤ 2*b)
    (h1 : b ≤ q) (h2 : q ≤ 5/4*b) (h3 : 0 ≤ r) (h4 : r ≤ 1/4) :
    q/2 ≤ h*(d+r*(d-e')) ∧ h*(d+r*(d-e')) ≤ 3*q := by
  have ha : -b ≤ h * (d - e') := by linarith only [hy,heb,hlo]
  have hb : h * (d - e') ≤ 2*b := by linarith only [hx,hep,hhi]
  constructor
  · linarith only [h2,hlo,hbp,mul_le_mul_of_nonneg_left ha h3,mul_le_mul_of_nonneg_right h4 hbp.le]
  linarith only [h1,hhi,hbp,mul_le_mul_of_nonneg_left hb h3,mul_le_mul_of_nonneg_right h4 hbp.le]

theorem Q_power_outer (hh : 0 < h) (hv : v < 9) (hl : 3/4 ≤ v) :
    Q f h v/2 ≤ h*deriv (fun x => Q f x v) h ∧
    h*deriv (fun x => Q f x v) h ≤ 3*Q f h v := by
    have eq : (fun x => Q f x v) = fun x => edge f x (1-v) := funext fun _ => zero_middle hl
    rw [zero_middle hl,eq]
    have ht : -8 < 1-v := by linarith
    obtain ⟨ha,hb⟩ := edge_power g hh ht
    constructor <;> linarith only [ha,hb,edge_pos g hh ht]

omit g in
theorem return_rule {q b e : ℝ → ℝ} {r : ℝ}
    (eq : ∀ x, q x = b x + r*(b x - e x)) (db : DifferentiableAt ℝ b h)
    (de : DifferentiableAt ℝ e h) (hb : 0 < b h) (he : 0 < e h) (heb : e h ≤ b h)
    (hex : e h ≤ h*deriv e h ∧ h*deriv e h ≤ 2*e h)
    (hlo : b h ≤ h*deriv b h) (hhi : h*deriv b h ≤ 2*b h)
    (hq : b h ≤ q h ∧ q h ≤ 5/4*b h) (hr : r ∈ Icc (0:ℝ) (1/4)) :
    q h/2 ≤ h*deriv q h ∧ h*deriv q h ≤ 3*q h := by
  have hd : HasDerivAt q (deriv b h + r*(deriv b h - deriv e h)) h := by
    rw [show q = fun x => b x + r*(b x - e x) from funext eq]
    exact db.hasDerivAt.add ((db.hasDerivAt.sub de.hasDerivAt).const_mul _)
  rw [hd.deriv]
  exact sum_bound hb he heb hex.1 hex.2 hlo hhi hq.1 hq.2 hr.1 hr.2

theorem edge_smooth_radial (hh : 0 < h) (ht : -8 < t) :
    ContDiffAt ℝ ∞ (fun y => edge f y t) h :=
  (edge_sm g hh ht).comp (f := fun y => (y,t)) (g := Function.uncurry (edge f)) h
    (contDiffAt_id.prodMk contDiffAt_const)

theorem Q_power_inner (hh : 0 < h) (hl : v ≤ 3/4) :
    Q f h v/2 ≤ h*deriv (fun x => Q f x v) h ∧
    h*deriv (fun x => Q f x v) h ≤ 3*Q f h v := by
  have ht : -8 < travel v := by linarith [travel_nn v]
  exact return_rule (b := B f) (e := fun x => edge f x (travel v)) (q := fun x => Q f x v)
    (fun _ => central hl) (g.B_gauge.d hh).differentiableAt
    ((edge_smooth_radial g hh ht).differentiableAt (by simp))
    (g.B_gauge.pos hh) (edge_pos g hh ht) (edge_range g hh (travel_nn v)).2
    (edge_power g hh ht) (g.B_gauge.low hh) (g.B_gauge.high hh)
    (Q_simple g hh hl) (ramp_range v)

theorem Q_power (hh : 0 < h) (hv : v < 9) :
    Q f h v/2 ≤ h*deriv (fun x => Q f x v) h ∧
    h*deriv (fun x => Q f x v) h ≤ 3*Q f h v := by
  rcases le_total (3/4) v with hl | hl
  · exact Q_power_outer g hh hv hl
  exact Q_power_inner g hh hl

theorem Q_dpos (hh : 0 < h) (hv : v < 9) :
    0 < deriv (fun x => Q f x v) h :=
  pos_of_mul_pos_right ((half_pos (Q_pos g hh hv)).trans_le (Q_power g hh hv).1) hh.le

end MountainPasses.Ridge.Sector
