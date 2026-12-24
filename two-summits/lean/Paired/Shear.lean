import Paired.Altitude
/-! The height-dependent depth shift. Extending the denominator using
the taper keeps it positive on the entire plane. -/
noncomputable section
open Set Real Filter Topology TwoSummits
open scoped ContDiff
namespace Paired.Third
open Sard
variable {x y u v : ℝ}

def active := Icc (1/2:ℝ) (3/2)
def χ (x : ℝ) := smoothTransition (1-4*(x-1)^2)
def q (x : ℝ) := 1-(taper x*x)^2/80
def change (x h : ℝ) := χ x * G (h / q x)
def bump (x y : ℝ) := change x (raw.hill (x,y))
def Y (x y : ℝ) := y + bump x y
def move (z : Plane) := (z.1,Y z.1 z.2)

theorem χ_range (x : ℝ) : χ x ∈ Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem χ_off (hx : x ∉ active) : χ x = 0 := by
  apply smoothTransition.zero_of_nonpos
  by_contra! h
  exact hx ⟨by nlinarith,by nlinarith⟩

theorem χ_smooth : ContDiff ℝ ∞ χ := by
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  unfold χ
  fun_prop

theorem q_pos (x : ℝ) : 0 < q x := by
  have ha : |taper x*x| ≤ 2 := by
    rcases le_total |x| 2 with hh|hh
    · rw [abs_mul,abs_of_nonneg (taper_nonneg x)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (smoothTransition.le_one _)).trans hh
    have hz : taper x = 0 := smoothTransition.zero_of_nonpos (by nlinarith [sq_abs x])
    rw [hz,zero_mul,abs_zero];norm_num
  unfold q
  linarith [sq_le_sq.mpr (ha.trans (le_abs_self (2:ℝ)))]

theorem q_smooth : ContDiff ℝ ∞ q := by unfold q;fun_prop

theorem full (hx : x ∈ active) : taper x = 1 :=
  taper_full (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)
theorem q_full (hx : x ∈ active) : q x = 1-x^2/80 := by rw [q,full hx,one_mul]
theorem q_ge (hx : x ∈ active) : 9/10 ≤ q x := by
  rw [q_full hx]
  nlinarith [hx.1,hx.2]

theorem change_mono (x : ℝ) : Monotone (change x) := by
  intro a b h
  exact mul_le_mul_of_nonneg_left (G_mono (div_le_div_of_nonneg_right h (q_pos x).le)) (χ_range x).1
theorem change_zero (x : ℝ) : change x 0 = 0 := by rw [change,zero_div,G_low le_rfl,mul_zero]
theorem change_nonneg (x : ℝ) {h : ℝ} (hh : 0 ≤ h) : 0 ≤ change x h :=
  (change_zero x).symm.le.trans (change_mono x hh)

theorem bump_smooth : ContDiff ℝ ∞ (fun z : Plane => bump z.1 z.2) := by
  have hχ := χ_smooth
  have hq := q_smooth
  have hg := G_smooth
  have hh := raw.smooth
  unfold bump change
  exact (hχ.comp contDiff_fst).mul (hg.comp (hh.div (hq.comp contDiff_fst) (fun z => (q_pos z.1).ne')))

theorem move_smooth : ContDiff ℝ ∞ move :=
  contDiff_fst.prodMk (contDiff_snd.add bump_smooth)
theorem Y_smooth (x : ℝ) : ContDiff ℝ ∞ (Y x) :=
  (move_smooth.comp (show ContDiff ℝ ∞ (fun y : ℝ => (x,y)) by fun_prop)).snd
theorem bump_col (x : ℝ) : ContDiff ℝ ∞ (bump x) :=
  by
    have hh := bump_smooth.comp (show ContDiff ℝ ∞ (fun y : ℝ => (x,y)) by fun_prop)
    simpa only [Function.comp_def] using hh

theorem off (hx : x ∉ active) (y : ℝ) : Y x y = y := by simp [Y,bump,change,χ_off hx]
theorem edge (x : ℝ) (hy : y ≤ -2 ∨ 2 ≤ y) : Y x y = y := by
  rw [Y,bump,raw_zero _ hy,change_zero,add_zero]

theorem on_near (hx : x ∈ active) (hy : y ∈ Icc (-2:ℝ) (-1)) :
    raw.hill (x,y) = 800*ramp (-2) (-1) y * (1-(x+ramp (-2) (-1) y)^2/80) := by
  rw [raw_height,colHeight,full hx,← near_R hy,← near_p hy,segment,segment]
  ring

theorem near_mono (hx : x ∈ active) :
    Monotone (fun u : ℝ => 800*ramp (-2) (-1) u * (1-(x+ramp (-2) (-1) u)^2/80)) := by
  have go {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (h : u ≤ v) :
      800*u*(1-(x+u)^2/80) ≤ 800*v*(1-(x+v)^2/80) := by
    have he : 0 ≤ 80-(x+v)^2-u*(2*x+v+u) := by
      nlinarith [hx.1,hx.2,hu.1,hu.2,hv.1,hv.2]
    linarith [mul_nonneg (sub_nonneg.mpr h) he]
  intro a b h
  exact go (ramp_range _ _ _) (ramp_range _ _ _) (smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right h _) (by norm_num)))

theorem shoulder (hx : x ∈ active) (hy : y ∈ Icc (-1:ℝ) (-1/4)) :
    710*q x ≤ raw.hill (x,y) := by
  let u := 1 - ramp (-1) (-1/4) y
  obtain ⟨ha,hb⟩ := ramp_range (-1) (-1/4) y
  have hu : u ∈ Icc (0:ℝ) 1 := ⟨by unfold u;linarith,by unfold u;linarith⟩
  have hp : p y = -u := by rw [← slope_p hy,segment];unfold u;ring
  have hr : R y = 720+80*u := by rw [← slope_R hy,segment];unfold u;ring
  have h₁ : 2*x*u+u^2 ≤ 4*u := by nlinarith [hu.1,hu.2,hx.2]
  have h₂ : 0 ≤ 720+80*u := by linarith [hu.1]
  have h₃ : (720+80*u)*(2*x*u+u^2) ≤ 800*(4*u) :=
    (mul_le_mul_of_nonneg_left h₁ h₂).trans
      (mul_le_mul_of_nonneg_right (by linarith [hu.2]) (by linarith [hu.1]))
  rw [raw_height,colHeight,full hx,hp,hr,q_full hx]
  have hq := q_ge hx
  rw [q_full hx] at hq
  linarith [mul_le_mul_of_nonneg_left hq hu.1,hu.1]

theorem later (hx : x ∈ active) (hy : y ∈ Icc (-1/4:ℝ) (11/8)) :
    710*q x ≤ raw.hill (x,y) := by
  have hp : 0 ≤ p y := by
    rcases le_total y (1/2) with h|h
    · rw [← rise_p ⟨hy.1,h⟩,segment];linarith [(ramp_range (-1/4) (1/2) y).1]
    rcases le_total y (3/4) with h'|h'
    · rw [← fall_p ⟨h,h'⟩,segment];linarith [(ramp_range (1/2) (3/4) y).2]
    rw [last_p h']
  have hu := (abs_le.mp (p_range y ⟨by linarith [hy.1],by linarith [hy.2]⟩)).2
  have hh : 710 ≤ R y := by
    rcases le_total y (1/2) with h|h
    · rw [← rise_R ⟨hy.1,h⟩,segment];linarith [(ramp_range (-1/4) (1/2) y).1]
    have he := falls.antitoneOn ⟨h,by linarith [hy.2]⟩ (by norm_num) hy.2
    rwa [end_at upper_R (by norm_num)] at he
  have hq : q x ≤ 1-(x-p y)^2/80 := by
    rw [q_full hx];nlinarith [hx.1]
  rw [raw_height,colHeight,full hx,one_mul]
  exact mul_le_mul hh hq (q_pos _).le (by linarith)

theorem plateau (hx : x ∈ active) (hy : y ∈ Icc (-1:ℝ) (11/8)) :
    bump x y = χ x*(1/2) := by
  apply congrArg (χ x * ·)
  apply G_high
  rw [le_div_iff₀ (q_pos x)]
  rcases le_total y (-1/4) with h|h
  · exact shoulder hx ⟨hy.1,h⟩
  exact later hx ⟨h,hy.2⟩

theorem last (hx : x ∈ active) (hy : 3/4 ≤ y) : raw.hill (x,y)/q x = R y := by
  rw [div_eq_iff (q_pos x).ne',raw_height,colHeight,full hx,last_p hy,q_full hx,sub_zero,one_mul]

end Paired.Third
