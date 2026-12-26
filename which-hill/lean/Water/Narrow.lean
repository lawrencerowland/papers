import Paired.Inverse

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Wrap
open Paired Paired.Sard Paired.Layout

/-! Restrict variations to two small discs without changing the crest.
The row factor on a changing strip is an affine function of the old
height at fixed x. This is the reason column laws survive. -/

def side (x : ℝ) := smoothTransition (256*x^2)
def gate (y : ℝ) := smoothTransition (16*y-1) * smoothTransition (16*(15/8-y)) *
    smoothTransition ((144/7)*((y-1)^2-1/16))

variable {x y : ℝ}

theorem side_smooth : ContDiff ℝ ∞ side := by
  have h : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  unfold side;fun_prop

theorem gate_smooth : ContDiff ℝ ∞ gate := by
  have h : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  unfold gate;fun_prop

theorem side_mem (x : ℝ) : side x ∈ Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem gate_mem (y : ℝ) : gate y ∈ Icc (0:ℝ) 1 := by
  have h : ∀ a b : ℝ, a ∈ Icc (0:ℝ) 1 → b ∈ Icc (0:ℝ) 1 → a*b ∈ Icc (0:ℝ) 1 :=
    fun _ _ ha hb => ⟨mul_nonneg ha.1 hb.1,mul_le_one₀ ha.2 hb.1 hb.2⟩
  unfold gate
  apply h
  · apply h <;> exact ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
  exact ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

@[simp] theorem side_zero : side 0 = 0 := by simp [side]
theorem side_full (h : 1/16 ≤ |x|) : side x = 1 :=
  smoothTransition.one_of_one_le (by nlinarith [sq_abs x])

theorem gate_full (hy : y ∈ Icc (1/8:ℝ) (29/16)) (h : 1/3 ≤ |y-1|) :
    gate y = 1 := by
  unfold gate
  rw [smoothTransition.one_of_one_le (show 1 ≤ 16*y-1 by linarith [hy.1]),
    smoothTransition.one_of_one_le (show 1 ≤ 16*(15/8-y) by linarith [hy.2]),
    smoothTransition.one_of_one_le (by nlinarith [sq_abs (y-1)] :
      1 ≤ (144/7)*((y-1)^2-1/16)),one_mul,one_mul]

theorem gate_support (hy : gate y ≠ 0) :
    y ∈ Ioo (1/16:ℝ) (15/8) ∧ track y = 0 := by
  have h1 : 1/16 < y := by
    by_contra! hl
    apply hy
    rw [gate,smoothTransition.zero_of_nonpos (show 16*y-1 ≤ 0 by linarith),
      zero_mul,zero_mul]
  have h2 : y < 15/8 := by
    by_contra! hl
    apply hy
    rw [gate,smoothTransition.zero_of_nonpos (show 16*(15/8-y) ≤ 0 by linarith),
      mul_zero,zero_mul]
  refine ⟨⟨h1,h2⟩,track_off (by linarith) ?_⟩
  by_contra! hl
  apply hy
  rw [gate,smoothTransition.zero_of_nonpos (show (144/7)*((y-1)^2-1/16) ≤ 0 by
    nlinarith [sq_abs (y-1),abs_nonneg (y-1)]),mul_zero]

variable {S : Set ℝ} (B : Layout S) (s : S)

def low := min B.m (Paired.segment B.d 2 B.m 0 (15/8))
def rowHeight (x y : ℝ) :=
  B.R s y - side x * gate y * (B.R s y - low B)
def narrow (z : Plane) := filled B.k (track z.2) (rowHeight B s z.1 z.2) z.1

theorem bounds_a : 1/8 ≤ B.a := by unfold Layout.a;linarith [B.short']
theorem bounds_d : B.d ≤ 29/16 := by unfold Layout.d;linarith [B.short']

theorem low_eq : low B = min B.m (B.R s (15/8)) := by
  rw [low,B.part_tail s (show (15/8:ℝ) ∈ Icc B.d 2 by
    constructor <;> linarith [bounds_d B])]

theorem low_pos : 0 < low B := by
  let t : S := ⟨B.M,B.top.1⟩
  rw [low_eq B t]
  exact lt_min B.hm ((B.crest t).positive (by norm_num))

theorem low_le (hg : gate y ≠ 0) : low B ≤ B.R s y := by
  have hy := (gate_support hg).1
  rw [low_eq B s]
  rcases le_total y 1 with h|h
  · apply le_trans (min_le_left _ _)
    have hb : B.R s (B.b s) ≤ B.R s y :=
      (B.crest s).above (y := y) ⟨by linarith [hy.1],h⟩
    rw [B.level] at hb
    exact (B.bottom.2 s.property).trans hb
  apply le_trans (min_le_right _ _)
  exact (B.last_arm s).antitoneOn ⟨h,by linarith [hy.2]⟩
    (by norm_num) hy.2.le

theorem narrow_smooth : ContDiff ℝ ∞ (narrow B s) := by
  have h := B.R_smooth s
  have ht := track_smooth
  have hu := side_smooth
  have hv := gate_smooth
  unfold narrow filled rowHeight
  fun_prop

theorem row_bounds (x y : ℝ) :
    rowHeight B s x y ≤ B.R s y ∧
    (0 < B.R s y → 0 < rowHeight B s x y) := by
  unfold rowHeight
  by_cases hg : gate y = 0
  · simp [hg]
  have hf := low_le B s hg
  have hb := gate_mem y
  have ha := side_mem x
  have hm := mul_le_one₀ ha.2 hb.1 hb.2
  have hh := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hf)
  exact ⟨sub_le_self _ (mul_nonneg (mul_nonneg ha.1 hb.1) (sub_nonneg.mpr hf)),
    fun _ => by linarith [low_pos B]⟩

theorem row_towards {t : ℝ} (x y : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    rowHeight B s x y ≤ rowHeight B s ((1-t)*x+t*track y) y := by
  unfold rowHeight
  by_cases hg : gate y = 0
  · simp [hg]
  rw [(gate_support hg).2,mul_zero,add_zero]
  have hs : side ((1-t)*x) ≤ side x := by
    apply smoothTransition.monotone
    rw [mul_pow]
    have hh : (1-t)^2 ≤ 1 := by nlinarith [ht.1,ht.2]
    linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg x)]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs (gate_mem y).1) (sub_nonneg.mpr (low_le B s hg))) _

theorem at_track (y : ℝ) : rowHeight B s (track y) y = B.R s y := by
  by_cases hg : gate y = 0
  · simp [rowHeight,hg]
  simp [rowHeight,(gate_support hg).2]


theorem narrow_le (hx : x ∈ strip) (hy : y ∈ strip) :
    narrow B s (x,y) ≤ B.terrain s (x,y) := by
  have hf : 71/80 ≤ 1-B.k*(x-track y)^2 := (B.crest s).factor hx hy
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (row_bounds B s x y).1
    (show 0 ≤ 1-B.k*(x-track y)^2 by linarith))
    (smoothTransition.nonneg _)

theorem ceiling (hx : x ∈ strip) (hy : y ∈ strip) : narrow B s (x,y) ≤ B.R s y :=
  (narrow_le B s hx hy).trans ((B.crest s).below hx hy)

theorem narrow_crest (hy : y ∈ strip) : narrow B s (track y,y) = B.R s y := by
  change filled B.k (track y) (rowHeight B s (track y) y) (track y) = _
  rw [at_track]
  exact (B.crest s).on_crest hy

theorem positive (hi : (x,y) ∈ Paired.Sard.inner) : 0 < narrow B s (x,y) := by
  have ht : 0 < taper x := smoothTransition.pos_of_pos (by
    have hx : x ∈ Ioo (-2:ℝ) 2 := hi.1
    nlinarith [hx.1,hx.2])
  have hf : 71/80 ≤ 1-B.k*(x-track y)^2 :=
    (B.crest s).factor (Ioo_subset_Icc_self hi.1) (Ioo_subset_Icc_self hi.2)
  have hr : 0 < B.R s y := (B.crest s).positive hi.2
  exact mul_pos ht (mul_pos ((row_bounds B s x y).2 hr) (by linarith))

theorem narrow_rim (hz : (x,y) ∈ frame) (hi : (x,y) ∉ Paired.Sard.inner) :
    narrow B s (x,y) = 0 := by
  by_cases hg : gate y = 0
  · simpa only [narrow,rowHeight,hg,mul_zero,zero_mul,sub_zero,B.formula] using
      (B.admissible s).rim (x,y) hz hi
  have hy := (gate_support hg).1
  have hl : x^2 = 4 := by
    have hx : x ∈ strip := ⟨hz.1.1,hz.2.1⟩
    rcases hx.1.eq_or_lt with e|e
    · rw [← e];norm_num
    rcases hx.2.eq_or_lt with f|f
    · rw [f];norm_num
    exact (hi ⟨⟨e,f⟩,by constructor <;> linarith [hy.1,hy.2]⟩).elim
  have ht : taper x = 0 := smoothTransition.zero_of_nonpos (by rw [hl];norm_num)
  simp [narrow,filled,ht]

end Water.Wrap
