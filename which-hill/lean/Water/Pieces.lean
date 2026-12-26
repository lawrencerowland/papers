import Water.Rescale

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff
namespace Water.Precision
open Paired Paired.Sard Paired.Layout
open Spiral Wrap
open Trade

/-! Four fixed smooth functions for the local chart. -/

def speedFactor : ℝ := 1 / (64*(speedLimit+1))
def dose (k : Bool) := if k then speedFactor else 0

theorem factor_range : speedFactor ∈ Ioc (0:ℝ) 1 := by
  have hh := speedLimit_nonneg
  unfold speedFactor
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

theorem dose_range (k : Bool) : dose k ∈ Icc (0:ℝ) 1 := by
  cases k
  · exact ⟨le_rfl,zero_le_one⟩
  exact Ioc_subset_Icc_self factor_range

def unitRing : Spiral.Ring := ⟨0,1/8,1,by norm_num,by norm_num⟩

def pivotY (w : Plane) := (spin unitRing (π/2) (xy.symm w)).im
def mark (q : Data) := q.1.2 * smoothTransition (1-64*(q.2.2.1^2+q.2.2.2^2))
def through (q : Data) :=
  q.1.1^2*(pivotY q.2.2)^2 + (1-q.1.1^2)*Trade.ramp ((pivotY q.2.2)^2) + mark q

def surplus (e y : ℝ) := 4-4*e^2+(y-centreY)^2
def auxiliary (q : Data) :=
  surplus q.1.1 q.2.1.2 - window 1 q.2.2.1*window 1 q.2.2.2 *
    (surplus q.1.1 q.2.1.2 - q.2.2.1^2) + mark q

def ribbon (q : Data) := taper q.2.1.1 *
  ((q.2.1.2-centreY)^2+(1-q.1.1^2)*Trade.ramp (q.2.2.2^2))

def background (e y : ℝ) :=
  (800 - (800-(200+e^2*surplus e y)) * curtain (1+centreY) (centreY-y) *
    curtain (1-centreY) (y-centreY)) * smoothTransition (y+2) * smoothTransition (2-y)
def fringe (y : ℝ) := window (1/2000) (y-1)+window (1/2000) (y+1)
def trace (y : ℝ) := window (1/2000) (y-1)-window (1/2000) (y+1)
def outside (q : Data) := taper q.2.1.1 *
  (background q.1.1 q.2.1.2 - fringe q.2.1.2 * (q.2.1.1-trace q.2.1.2)^2 - 200)

@[fun_prop] theorem pivotY_smooth : ContDiff ℝ ∞ pivotY :=
  Complex.imCLM.contDiff.comp ((spin_smooth _ _).comp xy.symm.contDiff)

@[fun_prop] theorem mark_smooth : ContDiff ℝ ∞ mark := by
  have h : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  unfold mark;fun_prop

theorem through_smooth : ContDiff ℝ ∞ through := by unfold through;fun_prop
theorem auxiliary_smooth : ContDiff ℝ ∞ auxiliary := by unfold auxiliary surplus;fun_prop
theorem ribbon_smooth : ContDiff ℝ ∞ ribbon := by unfold ribbon;fun_prop

theorem outside_smooth : ContDiff ℝ ∞ outside := by
  have h : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  unfold outside fringe trace background surplus;fun_prop

variable (B : Board) (k : Bool) {p : Plane} {v : ℂ}

def scaledCentre (p : Plane) := B.η⁻¹ • (p-xy hub)

theorem lift_eq : B.liftBy k = B.η^2 * dose k := by
  cases k
  · simp [dose]
  simp only [Board.lift_true,Board.δ,Board.r,dose,if_true,speedFactor]
  have hh := speedLimit_nonneg
  field_simp
  ring

theorem mark_eq (p : Plane) (v : ℂ) :
    B.drop k (‖xy.symm p-B.site v‖^2) =
      B.η^2 * mark (zoom B.η (B.η,dose k) (xy (B.site v)) p) := by
  rw [Board.drop,lift_eq,Board.patch_sq]
  change B.η^2 * dose k *
    smoothTransition (1-((p.1-v.re)^2+(p.2-B.row v)^2)/B.r^2) = _
  simp only [zoom,mark,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,
    smul_eq_mul,xy,Complex.equivRealProdCLM_apply,B.site_re,B.site_im,Board.r,← mul_assoc]
  congr 2
  ring

theorem scale_diff (p : Plane) :
    xy.symm (scaledCentre B p) = (B.η⁻¹:ℝ) • (xy.symm p-hub) := by
  rw [scaledCentre,map_smul,map_sub,ContinuousLinearEquiv.symm_apply_apply]

theorem scale_phase (p : Plane) :
    B.pivot.phase (xy.symm p) = unitRing.phase (xy.symm (scaledCentre B p)) := by
  rw [Spiral.Ring.phase,Spiral.Ring.phase,scale_diff]
  change 4*π * smoothTransition ((‖xy.symm p-hub‖^2-(B.η/8)^2)/(B.η^2-(B.η/8)^2)) =
    4*π * smoothTransition ((‖(B.η⁻¹:ℝ) • (xy.symm p-hub) - 0‖^2-(1/8)^2)/(1^2-(1/8)^2))
  rw [sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr B.pos)]
  congr 2
  rw [show B.η^2 - (B.η/8)^2 = B.η^2*(63/64) by ring]
  have hp := B.pos
  norm_num
  field_simp
  ring

def pivotAt (p : Plane) := spin B.pivot (π/2) (xy.symm p)
def raw (p : Plane) := B.land k (xy (pivotAt B p))

theorem scale_im (p : Plane) :
    (pivotAt B p).im-B.b = B.η*pivotY (scaledCentre B p) := by
  have he : pivotAt B p-hub = (B.η:ℂ)*spin unitRing (π/2) (xy.symm (scaledCentre B p)) := by
    rw [pivotAt,spin,spin,scale_phase]
    change hub + _ * (xy.symm p-hub) - hub =
      (B.η:ℂ) * (0 + _ * (xy.symm (scaledCentre B p)-0))
    rw [add_sub_cancel_left,zero_add,sub_zero,scale_diff,Complex.real_smul,Complex.ofReal_inv]
    have hh : (B.η:ℂ) ≠ 0 := by exact_mod_cast B.pos.ne'
    field_simp
  have hr := congrArg Complex.im he
  rw [Complex.sub_im,Complex.im_ofReal_mul] at hr
  exact hr

end Water.Precision
