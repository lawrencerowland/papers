import Water.Ang

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff
namespace Water.Precision
open Paired Paired.Sard Paired.Layout
open Spiral Wrap
open Trade

/-! The alternating vertices lie in a fixed disc. Their separation
and the distances of nonzero vertices from the two axes are ≥ c/m. -/

def vertex (m j : ℕ) :=
  (((1/250:ℝ)):ℂ) * (cis (π/4+2*angle m j)-cis (π/4))

def spacing (m : ℕ) : ℝ := 1/(100000*m)
def corners (m : ℕ) := (Finset.range (2*m)).image (vertex m)
def index (m : ℕ) := Function.invFunOn (vertex m) (Iio (2*m))
def evenSide (j : ℕ) := decide (j % 2 = 0)
def colour (m : ℕ) (z : ℂ) := evenSide (index m z)

variable {m i j : ℕ}

@[simp] theorem vertex_zero (m : ℕ) : vertex m 0 = 0 := by simp [vertex]

theorem vertex_norm (m j : ℕ) : ‖vertex m j‖ < 1/100 := by
  rw [vertex,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (norm_sub_le _ _)
    (show (0:ℝ) ≤ 1/250 by norm_num))
  simp only [cis_norm];norm_num

theorem chord_diff (m i j : ℕ) :
    vertex m j - vertex m i =
    ((sin (angle m j-angle m i)/125:ℝ):ℂ) * cis (3*π/4 + (angle m j+angle m i)) := by
  rw [vertex,vertex,← mul_sub,sub_sub_sub_cancel_right,cis_chord]
  rw [show (π/4+2*angle m j-(π/4+2*angle m i))/2 = angle m j-angle m i by ring,
    show (π/4+2*angle m j+(π/4+2*angle m i))/2+π/2 =
      3*π/4 + (angle m j+angle m i) by ring]
  push_cast
  ring

theorem spacing_pos (hm : 0 < m) : 0 < spacing m := by unfold spacing;positivity

theorem spacing_cap (hm : 0 < m) : spacing m ≤ 1/1000 := by
  have h : (1:ℝ) ≤ m := by exact_mod_cast hm
  unfold spacing
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem gap_ordered (h : i < j) (hj : j < 2*m) :
    8*spacing m ≤ ‖vertex m j - vertex m i‖ := by
  have hm : 0 < m := by omega
  have h1 : 0 < j-i := by omega
  have h2 : j-i < 2*m := by omega
  have he : angle m j-angle m i = angle m (j-i) := by
    unfold angle;rw [Nat.cast_sub h.le];ring
  have hs := sin_pos_of_pos_of_lt_pi (angle_positive hm h1) (angle_bounds h2)
  rw [chord_diff,he,norm_mul,cis_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  unfold spacing
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [sin_lower h1 h2]

theorem vertex_gap (hi : i < 2*m) (hj : j < 2*m) (h : i ≠ j) :
    8*spacing m ≤ ‖vertex m j-vertex m i‖ := by
  rcases h.lt_or_gt with h|h
  · exact gap_ordered h hj
  rw [norm_sub_rev];exact gap_ordered h hi

theorem vertex_inj (m : ℕ) : InjOn (vertex m) (Iio (2*m)) := by
  intro i hi j hj he
  by_contra hn
  have ha := vertex_gap hi hj hn
  rw [he,sub_self,norm_zero] at ha
  have h : j < 2*m := hj
  linarith [spacing_pos (show 0 < m by omega)]

theorem index_vertex (h : j < 2*m) : index m (vertex m j) = j :=
  (vertex_inj m).leftInvOn_invFunOn h

theorem corner (h : j < 2*m) : vertex m j ∈ corners m :=
  Finset.mem_image_of_mem _ (Finset.mem_range.mpr h)

theorem vertex_axes (hm : Odd m) (hj : j < 2*m) (hn : j ≠ 0) :
    4*spacing m ≤ |(vertex m j).re| ∧ 4*spacing m ≤ |(vertex m j).im| := by
  have hm' : 0 < m := by omega
  have hs := sin_pos_of_pos_of_lt_pi (angle_positive hm' (Nat.pos_of_ne_zero hn)) (angle_bounds hj)
  have hh := skew_lower hm (Nat.pos_of_ne_zero hn) hj
  have he := chord_diff m 0 j
  rw [vertex_zero,sub_zero,angle_zero,sub_zero,add_zero,
    show 3*π/4+angle m j=skew m j+π/2 by unfold skew;ring] at he
  rw [he,Complex.re_ofReal_mul,Complex.im_ofReal_mul,cis_re,cis_im,cos_add_pi_div_two,
    sin_add_pi_div_two,abs_mul,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < sin (angle m j)/125)]
  unfold spacing
  constructor <;> rw [← mul_div_assoc,div_le_iff₀ (by positivity)] <;>
    linarith [hh.1,hh.2]

theorem odd_pos (hm : Odd m) : 0 < m := by obtain ⟨_,h⟩ := hm.exists_bit1;omega

def polygon (hm : Odd m) : Board where
  A := corners m
  colour := colour m
  θ := 3*π/4
  η := spacing m
  zero := by simpa using corner (show 0 < 2*m by have := odd_pos hm;omega)
  start := by
    have he := index_vertex (show 0 < 2*m by have := odd_pos hm;omega)
    rw [vertex_zero] at he
    rw [colour,he];rfl
  small := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact vertex_norm _ _
  pos := spacing_pos (odd_pos hm)
  cap := spacing_cap (odd_pos hm)
  gap := by
    intro z hz w hw he
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
    exact vertex_gap (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
      fun h => he (congrArg _ h.symm)
  axes := by
    intro z hz he
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    exact vertex_axes hm (Finset.mem_range.mp hj) (by intro h;rw [h,vertex_zero] at he;contradiction)

end Water.Precision
