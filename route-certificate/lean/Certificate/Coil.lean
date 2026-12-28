import Certificate.Aisle
import Water.Pivot

noncomputable section
open Set Metric Filter Topology Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account Can)
open Water.Wrap Water.Spiral Water.Trade
namespace Route.Gate

variable {ε x y u s t a b c d : ℝ} {N : Ruler} {n : ℕ}

/-- A twist of an annulus away from the direct walk. The old opening lies
entirely inside its inner circle. Both radii are in kilometres. -/
def ringAt : Spiral.Ring := ⟨⟨1.5,0⟩,0.2,0.4,by norm_num,by norm_num⟩

def radius (p : Plane) := ‖xy.symm p-ringAt.c‖

theorem xx (p : Plane) : (xy.symm p).re = p.1 := by simp [xy]
theorem yy (p : Plane) : (xy.symm p).im = p.2 := by simp [xy]
theorem radial (p : Plane) :
    |p.1-1.5| ≤ radius p ∧ |p.2| ≤ radius p := by
  unfold radius
  exact ⟨by simpa only [Complex.sub_re,xx,show ringAt.c.re = 1.5 from rfl]
      using Complex.abs_re_le_norm (xy.symm p-ringAt.c),
    by simpa only [Complex.sub_im,yy,show ringAt.c.im = 0 from rfl,sub_zero]
      using Complex.abs_im_le_norm (xy.symm p-ringAt.c)⟩

theorem circle (p : Plane) : (radius p)^2 = (p.1-1.5)^2 + p.2^2 := by
  rw [radius,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,xx,yy]
  change (p.1-1.5)*(p.1-1.5)+(p.2-0)*(p.2-0) = _
  ring

theorem inside_box : Fits ringAt := by
  refine ⟨?_,?_,?_⟩
  · intro z hz
    have h := radial (xy z)
    have he : radius (xy z) ≤ 0.4 := by rw [radius,xy.symm_apply_apply];exact hz
    have hx := abs_le.mp (h.1.trans he)
    have hy := abs_le.mp (h.2.trans he)
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · exact le_trans (by norm_num [ringAt]) (radial (-1,-1)).1
  exact le_trans (by norm_num [ringAt]) (radial (1,1)).1

def angle (n : ℕ) := (n:ℝ)*(2*π)
def wind (n : ℕ) := rotateDisk ringAt (angle n) inside_box
def terrain (n : ℕ) (ε : ℝ) := base ε ∘ (wind n).map
def phaseAt (n : ℕ) (p : Plane) :=
  angle n*(1-ringAt.phase (xy.symm p)/(4*π))

theorem phase_cont (n : ℕ) : Continuous (phaseAt n) := by
  exact continuous_const.mul (continuous_const.sub
    ((ringAt.phase_smooth.continuous.comp xy.symm.continuous).div_const _))

theorem outer_zero (n : ℕ) {p : Plane} (h : 0.4 ≤ radius p) : phaseAt n p = 0 := by
  rw [phaseAt,ringAt.phase_outer h,div_self (by positivity : (4:ℝ)*π ≠ 0),
    sub_self,mul_zero]

theorem inner_full (n : ℕ) {p : Plane} (h : radius p ≤ 0.2) : phaseAt n p = angle n := by
  rw [phaseAt,ringAt.phase_inner h,zero_div,sub_zero,mul_one]

theorem wind_eq (n : ℕ) (p : Plane) :
    xy.symm ((wind n).map p) =
      ringAt.c + cis (phaseAt n p)*(xy.symm p-ringAt.c) := by
  change xy.symm (xy (spin ringAt (angle n) (xy.symm p))) = _
  rw [xy.symm_apply_apply]
  rfl

theorem radius_wind (n : ℕ) (p : Plane) :
    radius ((wind n).map p) = radius p := by
  rw [radius,wind_eq,add_sub_cancel_left,norm_mul,cis_norm,one_mul];rfl

theorem fixed_diagonal (n : ℕ) (ht : t ≤ 1) : (wind n).map (t,t) = (t,t) := by
  have hu : 0.4 ≤ radius (t,t) := le_trans (by
    change (0.4:ℝ) ≤ |t-1.5|
    linarith [neg_le_abs (t-1.5)]) (radial _).1
  apply xy.symm.injective
  rw [wind_eq,outer_zero _ hu,cis_zero,one_mul,add_sub_cancel]

theorem smooth_terrain (n : ℕ) (he : ε ∈ Icc (0:ℝ) 1) :
    Admissible (terrain n ε) := (wind n).admissible (base_admissible he)

theorem floors_invariant (W : Warp) (f : Plane → ℝ) :
    floors (f ∘ W.map) = floors f := by
  ext v
  constructor
  · rintro ⟨X,Y,h,hv⟩
    exact ⟨_,_,W.walk h,hv⟩
  rintro ⟨X,Y,h,hv⟩
  refine ⟨_,_,W.flip.walk h,?_⟩
  intro t ht
  change v ≤ f (W.map (W.map.symm (X t,Y t)))
  rw [W.map.apply_symm_apply]
  exact hv t ht

theorem terrain_pass (n : ℕ) (he : ε ∈ Icc (0:ℝ) 1) :
    bestPass (terrain n ε) = 400 := by
  rw [bestPass,terrain,floors_invariant]
  exact pass he

end Route.Gate
