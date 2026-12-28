import Certificate.Entry

noncomputable section
open Set Metric Filter Topology Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account Can)
open Water.Wrap Water.Spiral Water.Trade
namespace Route.Gate

variable {ε x y u s t a b c d : ℝ} {N : Ruler} {n : ℕ}


variable {z : ℝ} {p : Plane} {k : ℕ}

/-- Multiply the rotated position by i on the way in, and by -i when
reading the other approach backwards. In either case it then lies
strictly to the right of the imaginary axis up to the inner circle. -/
def viewed (n : ℕ) (z : ℝ) (p : Plane) : ℂ :=
  (z:ℂ)*Complex.I*(xy.symm ((wind n).map p)-ringAt.c)

def bearing (n : ℕ) (z : ℝ) (p : Plane) :=
  phaseAt n p - (viewed n z p).arg

theorem view_real (n : ℕ) (z : ℝ) (p : Plane) :
    (viewed n z p).re = -(z*crossY n p) := by
  simp only [viewed,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.sub_im,yy,
    show ringAt.c.im = 0 from rfl,crossY]
  ring

theorem view_norm (n : ℕ) (hz : |z| = 1) (p : Plane) :
    ‖viewed n z p‖ = radius p := by
  rw [viewed,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,hz,
    Complex.norm_I,one_mul,one_mul]
  exact radius_wind n p

theorem bearing_cont (h : z*crossY n p < 0) :
    ContinuousAt (bearing n z) p := by
  have hv : Continuous (viewed n z) := continuous_const.mul
    ((xy.symm.continuous.comp (wind n).map.continuous).sub continuous_const)
  have ha : viewed n z p ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
    (Or.inl (by rw [view_real];linarith))
  exact (phase_cont _).continuousAt.sub
    ((Complex.continuousAt_arg ha).comp hv.continuousAt)

theorem bearing_bounds (h : z*crossY n p < 0) :
    bearing n z p ∈ Icc (phaseAt n p-π/2) (phaseAt n p+π/2) := by
  have ha := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr
    (show 0 ≤ (viewed n z p).re by rw [view_real];linarith))
  unfold bearing
  exact ⟨by linarith [ha.2],by linarith [ha.1]⟩

theorem unwind (n : ℕ) (hz : |z| = 1) (p : Plane) :
    cis (bearing n z p) * ((z:ℂ)*Complex.I*(xy.symm p-ringAt.c)) = (radius p:ℂ) := by
  let v := viewed n z p
  have hn : (radius p:ℂ)*cis v.arg = v := by
    rw [← view_norm n hz]
    exact Complex.norm_mul_exp_arg_mul_I _
  apply mul_right_cancel₀ (show cis v.arg ≠ 0 from
    norm_ne_zero_iff.mp (by rw [cis_norm];exact one_ne_zero))
  rw [hn,mul_right_comm,← cis_add,
    show bearing n z p + v.arg = phaseAt n p from sub_add_cancel _ _]
  unfold v viewed
  rw [wind_eq,add_sub_cancel_left]
  ring

def mark (k : ℕ) := (k:ℝ)*π + π/2

theorem mark_succ (k : ℕ) : mark (k+1) = mark k + π := by
  unfold mark
  push_cast
  ring

theorem cis_mark (k : ℕ) : cis (mark k) = ((-1:ℝ)^k : ℝ) * (Complex.I:ℂ) := by
  induction k with
  | zero =>
    simp only [mark,Nat.cast_zero,zero_mul,zero_add,cis_quarter,pow_zero,
      Complex.ofReal_one,one_mul]
  | succ k ih =>
    have hp : cis π = -1 := by rw [cis,Complex.exp_pi_mul_I]
    rw [mark_succ,cis_add,ih,hp,pow_succ,Complex.ofReal_mul,Complex.ofReal_neg,
      Complex.ofReal_one]
    ring

theorem forced_x (hz : |z| = 1) (hg : bearing n z p = mark k) :
    -(z*(p.1-1.5)) = (-1:ℝ)^k*radius p := by
  have h := unwind n hz p
  rw [hg,cis_mark] at h
  have h' := congrArg Complex.re h
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.sub_re,xx,show ringAt.c.re = 1.5 from rfl] at h'
  have ha : ((-1:ℝ)^k)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul];norm_num
  calc
    _ = (-1:ℝ)^k*((-1:ℝ)^k*(-(z*(p.1-1.5)))) := by rw [← mul_assoc,← sq,ha,one_mul]
    _ = _ := by congr 1;linarith

end Route.Gate
