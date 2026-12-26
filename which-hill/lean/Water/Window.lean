import Water.Rise

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Trade
open Paired Paired.Sard Paired.Layout
open Spiral Wrap

/-! Separate the two narrow summit regions from every site.
The auxiliary corrections have disjoint supports. -/

def window (d x : ℝ) := smoothTransition (2-2*(x/d)^2)

@[fun_prop] theorem window_smooth (d : ℝ) : ContDiff ℝ ∞ (window d) := by
  have h : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  by_cases hd : d = 0
  · unfold window;simp only [hd,div_zero];fun_prop
  unfold window
  fun_prop (disch := assumption)

variable {d x y : ℝ}

theorem window_bound (d x : ℝ) : window d x ∈ Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem window_on (hd : 0 < d) (h : |x| ≤ d/2) : window d x = 1 := by
  have ht : |x/d| ≤ 1/2 := by
    rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
    linarith
  exact smoothTransition.one_of_one_le (by nlinarith [sq_abs (x/d),abs_nonneg (x/d)])

theorem window_off (hd : 0 < d) (h : d ≤ |x|) : window d x = 0 := by
  have ht : 1 ≤ |x/d| := by rw [abs_div,abs_of_pos hd];exact (one_le_div hd).mpr h
  exact smoothTransition.zero_of_nonpos (by nlinarith [sq_abs (x/d)])

theorem window_anti (d : ℝ) (h : x^2 ≤ y^2) : window d y ≤ window d x := by
  apply smoothTransition.monotone
  rw [div_pow,div_pow]
  linarith [div_le_div_of_nonneg_right h (sq_nonneg d)]

namespace Board
variable (B : Board) {v w z : ℂ}

def width (_ : Board) : ℝ := 1/2000
theorem width_pos : 0 < B.width := by norm_num [width]
theorem width_bound : B.width < 1/1000 := by norm_num [width]

def crown (y : ℝ) := window B.width (y-1)+window B.width (y+1)
def route (y : ℝ) := window B.width (y-1)-window B.width (y+1)

@[fun_prop] theorem crown_smooth : ContDiff ℝ ∞ B.crown := by unfold crown;fun_prop
@[fun_prop] theorem route_smooth : ContDiff ℝ ∞ B.route := by unfold route;fun_prop

theorem crown_off (hl : B.width ≤ |y-1|) (hr : B.width ≤ |y+1|) :
    B.crown y = 0 ∧ B.route y = 0 := by
  simp [crown,route,window_off B.width_pos hl,window_off B.width_pos hr]

theorem crown_zero (h : |y-B.b| ≤ 1/20) :
    B.crown y = 0 ∧ B.route y = 0 := by
  obtain ⟨hl,hr⟩ := abs_le.mp h
  apply B.crown_off
  · linarith [neg_le_abs (y-1),B.width_bound,B.b_eq]
  linarith [le_abs_self (y+1),B.width_bound,B.b_eq]

theorem crown_aux (hv : v ∈ B.A) (hn : v ≠ 0) (hy : B.pocket v x y) :
    B.crown y = 0 ∧ B.route y = 0 :=
  B.crown_zero ((B.pocket_y hv hn hy).2.le.trans (by norm_num))

theorem crown_shelf (he : B.crown y ≠ 0) : y ∈ Icc (-3/2:ℝ) (3/2) := by
  by_contra hn
  apply he
  apply And.left (b := B.route y = 0)
  apply B.crown_off
  · by_contra! h
    exact hn (by constructor <;> linarith [(abs_lt.mp h).1,(abs_lt.mp h).2,B.width_bound])
  by_contra! h
  exact hn (by constructor <;> linarith [(abs_lt.mp h).1,(abs_lt.mp h).2,B.width_bound])

theorem crown_bounds (y : ℝ) : B.crown y ∈ Icc (0:ℝ) 1 := by
  unfold crown
  rcases le_total 0 y with h|h
  · rw [window_off B.width_pos (show B.width ≤ |y+1| by linarith [B.width_bound,le_abs_self (y+1)]),
      add_zero]
    exact window_bound _ _
  rw [window_off B.width_pos (show B.width ≤ |y-1| by linarith [B.width_bound,neg_le_abs (y-1)]),
    zero_add]
  exact window_bound _ _

theorem route_bound (y : ℝ) : |B.route y| ≤ 1 := by
  unfold route
  have h := window_bound B.width (y-1)
  have j := window_bound B.width (y+1)
  exact abs_le.mpr (by constructor <;> linarith [h.1,h.2,j.1,j.2])

theorem crown_near : B.crown (-1) = 1 ∧ B.route (-1) = -1 := by
  have hm := window_on B.width_pos (show |(-1:ℝ)+1| ≤ B.width/2 by
    norm_num;linarith [B.width_pos])
  have hn := window_off B.width_pos (show B.width ≤ |(-1:ℝ)-1| by norm_num;linarith [B.width_bound])
  rw [crown,route,hm,hn]
  norm_num

theorem crown_far : B.crown 1 = 1 ∧ B.route 1 = 1 := by
  have hm := window_on B.width_pos (show |(1:ℝ)-1| ≤ B.width/2 by norm_num;linarith [B.width_pos])
  have hn := window_off B.width_pos (show B.width ≤ |(1:ℝ)+1| by norm_num;linarith [B.width_bound])
  rw [crown,route,hm,hn]
  norm_num

def shade (v : ℂ) (x y : ℝ) :=
  window B.η (x-v.re)*window B.η (y-B.row v)

@[fun_prop] theorem shade_smooth (v : ℂ) :
    ContDiff ℝ ∞ (fun p : Plane => B.shade v p.1 p.2) := by
  unfold shade;fun_prop

theorem shade_bounds (v : ℂ) (x y : ℝ) : B.shade v x y ∈ Icc (0:ℝ) 1 := by
  have h := window_bound B.η (x-v.re)
  have k := window_bound B.η (y-B.row v)
  exact ⟨mul_nonneg h.1 k.1,mul_le_one₀ h.2 k.1 k.2⟩

theorem shade_off (h : ¬ B.pocket v x y) : B.shade v x y = 0 := by
  by_cases he : |x-v.re| < B.η
  · rw [shade,window_off B.pos (not_lt.mp (fun hh => h ⟨he,hh⟩)),mul_zero]
  rw [shade,window_off B.pos (not_lt.mp he),zero_mul]

theorem shade_full (h : |x-v.re| ≤ B.η/2) (j : |y-B.row v| ≤ B.η/2) :
    B.shade v x y = 1 := by
  rw [shade,window_on B.pos h,window_on B.pos j,one_mul]

theorem shade_near (h : B.shade v x y ≠ 0) : B.pocket v x y := by
  by_contra he
  exact h (B.shade_off he)

theorem shade_anti (v : ℂ) (y : ℝ) {x u : ℝ} (h : (x-v.re)^2 ≤ (u-v.re)^2) :
    B.shade v u y ≤ B.shade v x y :=
  mul_le_mul_of_nonneg_right (window_anti _ h) (window_bound ..).1

end Board
end Water.Trade
