import Missing.Ridge

/-! Physical coordinates (kilometres) and auxiliary chart coordinates.
Both changes use the same scaling. The second also uses a shear and a flip. -/

noncomputable section
open Filter MeasureTheory Set Topology Real Paired
open scoped ContDiff

namespace Missing

open Paired.Sard Paired.Layout Metric
variable {E : Set ℝ} {x y u v : ℝ}

variable {p : Plane}

def central := Ioo (-(1:ℝ)/4) (1/4) ×ˢ Ioo (-(1:ℝ)/4) (1/4)
def remote := Ioo (5/4:ℝ) (8/5) ×ˢ Ioo (-(1:ℝ)/4) (1/4)
theorem central_open : IsOpen central := isOpen_Ioo.prod isOpen_Ioo
theorem remote_open : IsOpen remote := isOpen_Ioo.prod isOpen_Ioo

theorem central_small (hp : p ∈ central) : |p.1| < 1/4 ∧ |p.2| < 1/4 :=
  ⟨abs_lt.mpr ⟨by linarith [hp.1.1],hp.1.2⟩,abs_lt.mpr ⟨by linarith [hp.2.1],hp.2.2⟩⟩

theorem remote_small (hp : p ∈ remote) : |p.1| < 8/5 ∧ |p.2| < 1/4 :=
  ⟨abs_lt.mpr ⟨by linarith [hp.1.1],hp.1.2⟩,abs_lt.mpr ⟨by linarith [hp.2.1],hp.2.2⟩⟩

theorem central_sub : central ⊆ frame := by
  intro p hp
  have hh := central_small hp
  have hx := abs_lt.mp hh.1
  have hy := abs_lt.mp hh.2
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem remote_sub : remote ⊆ frame := by
  intro p hp
  have hh := remote_small hp
  have hx := abs_lt.mp hh.1
  have hy := abs_lt.mp hh.2
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem separate (hp : p ∈ central) : p ∉ remote :=
  fun h => by linarith [hp.1.2,h.1.1]

namespace Plan
variable (P : Plan E)

def nearXY (p : Plane) : Plane := P.D₀ • p
def farXY (p : Plane) : Plane :=
  (P.D₀*p.2, P.D₀*(3/2-p.1)-2*(P.D₀*p.2)^2)
def nearInv (q : Plane) : Plane := (q.1/P.D₀,q.2/P.D₀)
def farInv (q : Plane) : Plane := (3/2-(q.2+2*q.1^2)/P.D₀,q.1/P.D₀)

theorem near_smooth : ContDiff ℝ ∞ P.nearXY := by unfold nearXY; fun_prop
theorem far_smooth : ContDiff ℝ ∞ P.farXY := by unfold farXY; fun_prop
theorem nearInv_smooth : ContDiff ℝ ∞ P.nearInv := by unfold nearInv; fun_prop
theorem farInv_smooth : ContDiff ℝ ∞ P.farInv := by unfold farInv; fun_prop

theorem near_eq (p : Plane) : P.nearXY p = (P.D₀*p.1,P.D₀*p.2) := rfl

theorem near_inverse (q : Plane) : P.nearXY (P.nearInv q) = q := by
  rw [P.near_eq,nearInv]
  simp [mul_div_cancel₀ _ P.Dpos.ne']
theorem inverse_near (p : Plane) : P.nearInv (P.nearXY p) = p := by
  rw [nearInv,P.near_eq]
  simp [mul_div_cancel_left₀ _ P.Dpos.ne']
theorem far_inverse (q : Plane) : P.farXY (P.farInv q) = q := by
  rw [farXY,farInv]
  simp [mul_div_cancel₀ _ P.Dpos.ne']
theorem inverse_far (p : Plane) : P.farInv (P.farXY p) = p := by
  rw [farInv,farXY]
  simp [mul_div_cancel_left₀ _ P.Dpos.ne']

def zone := {q : Plane | q.1^2 ≤ 1+2*P.A₀ ∧ |q.2| ≤ 3}
theorem zone_closed : IsClosed P.zone :=
  (isClosed_le (continuous_fst.pow 2) continuous_const).inter
    (isClosed_le continuous_snd.abs continuous_const)

theorem small_u (h : (P.D₀*x)^2 ≤ 1+2*P.A₀) : |x| < 1/4 := by
  have hp := P.Dpos
  have hD : P.D₀ = 1000*P.A₀ := rfl
  have he : |P.D₀*x| < P.D₀/4 := by
    nlinarith [sq_abs (P.D₀*x),P.big,P.wide]
  rw [abs_mul,abs_of_pos hp] at he
  exact lt_of_mul_lt_mul_left (by linarith : P.D₀*|x| < P.D₀*(1/4)) hp.le

theorem near_zone (h : P.nearXY p ∈ P.zone) : p ∈ central := by
  have hx := abs_lt.mp (P.small_u (x := p.1) h.1)
  have hy : |P.D₀*p.2| ≤ 3 := h.2
  rw [abs_mul,abs_of_pos P.Dpos] at hy
  have ht : |p.2| < 1/4 := lt_of_mul_lt_mul_left
    (by linarith [P.wide] : P.D₀*|p.2| < P.D₀*(1/4)) P.Dpos.le
  exact ⟨⟨by linarith,hx.2⟩,by linarith [(abs_lt.mp ht).1],(abs_lt.mp ht).2⟩

theorem far_zone (h : P.farXY p ∈ P.zone) : p ∈ remote := by
  have hy := abs_lt.mp (P.small_u (x := p.2) h.1)
  have hu : (P.D₀*p.2)^2 ≤ 1+2*P.A₀ := h.1
  have hv := abs_le.mp (show |P.D₀*(3/2-p.1)-2*(P.D₀*p.2)^2| ≤ 3 from h.2)
  have hh : P.D₀ = 1000*P.A₀ := rfl
  have hx : 5/4 < p.1 := lt_of_mul_lt_mul_left
    (by linarith [P.big] : P.D₀*(5/4) < P.D₀*p.1) P.Dpos.le
  have hx' : p.1 < 8/5 := lt_of_mul_lt_mul_left
    (by linarith [P.wide,sq_nonneg (P.D₀*p.2)] : P.D₀*p.1 < P.D₀*(8/5)) P.Dpos.le
  exact ⟨⟨hx,hx'⟩,by linarith,hy.2⟩

def raw (p : Plane) := P.U p.1 - (P.D₀*(p.2-track p.1))^2
def fixed (p : Plane) := taper p.1 * taper p.2 * P.Φ (P.raw p)

theorem raw_smooth : ContDiff ℝ ∞ P.raw := by
  have hu := P.U_smooth
  have ht := track_smooth
  unfold raw
  fun_prop
theorem fixed_smooth : ContDiff ℝ ∞ P.fixed := by
  have hr := P.raw_smooth
  have hφ := P.Φ_smooth
  unfold fixed
  fun_prop

end Plan

end Missing
