import Paired.Flanks
/-! Parameters chosen once for an entire compact set of passes.
The clock is allowed to have total length zero for a singleton. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace Paired
open Slide Gap

theorem flank_low {M r : ℝ} (hm : M < 800) (hr : 1/3 ≤ |r|) :
    hilltop M r ≤ hilltop M (1/3) := by
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (smoothTransition.monotone (by nlinarith [sq_abs r])) (by linarith))

theorem gap_below {M : ℝ} (hm : M < 800) :
    ∃ k ∈ Ioc (0:ℝ) (1/80), M ≤ 800-8*(800*k) ∧ hilltop M (1/3) ≤ 800-8*(800*k) := by
  have hh : hilltop M (1/3) < 800 := by
    have h1 : smoothTransition (1-16/9*(1/3)^2) < 1 := by
      exact (step_strict (a := 1-16/9*(1/3)^2) (b := 1)
        (by norm_num) (by norm_num) (by norm_num)).trans_le (smoothTransition.le_one _)
    unfold hilltop
    nlinarith
  let B := max M (hilltop M (1/3))
  have hb : B < 800 := max_lt hm hh
  let k := min (1/80) ((800-B)/6400)
  have hp : 0 < k := lt_min (by norm_num) (by linarith)
  have he : B ≤ 800-8*(800*k) := by
    unfold k
    linarith [min_le_right (1/80) ((800-B)/6400)]
  exact ⟨k,⟨hp,min_le_left ..⟩,(le_max_left ..).trans he,(le_max_right ..).trans he⟩

structure Layout (S : Set ℝ) where
  valid : Thin S
  m : ℝ
  M : ℝ
  bottom : IsLeast S m
  top : IsGreatest S M
  c : ℝ
  scale : 0 < c
  short : clock S c M ≤ 1/16
  slide : ∀ t ∈ Icc (0:ℝ) (clock S c M), Good t
  k : ℝ
  curv : k ∈ Ioc (0:ℝ) (1/80)
  low : M ≤ 800-8*(800*k)
  flank : hilltop M (1/3) ≤ 800-8*(800*k)

namespace Layout
variable {S : Set ℝ}

theorem exists_layout (h : Thin S) : Nonempty (Layout S) := by
  obtain ⟨m,hm⟩ := h.compact.exists_isLeast h.nonempty
  obtain ⟨M,hM⟩ := h.compact.exists_isGreatest h.nonempty
  obtain ⟨δ,hd,hg⟩ := Slide.small
  obtain ⟨c,hc,hl⟩ := alloc h (lt_min (by norm_num : (0:ℝ) < 1/16) hd)
  have he : clock S c M < min (1/16) δ := by rwa [clock,prefix_max hM]
  obtain ⟨hk,hk'⟩ := lt_min_iff.mp he
  obtain ⟨k,hp,h₁,h₂⟩ := gap_below (h.bounds hM.1).2
  exact ⟨⟨h,m,M,hm,hM,c,hc,hk.le,fun t ht => hg t ⟨ht.1,ht.2.trans hk'.le⟩,
    k,hp,h₁,h₂⟩⟩

variable (B : Layout S) (s : S)
def H := climb S B.m B.c
def L := clock S B.c B.M
def t := clock S B.c s.val
def a := 1/4-2*B.L
def b := B.a+B.L-B.t s
def l := left (B.t s)
def r := right (B.t s)
def d := 7/4+B.L
def e := B.d-3*B.t s

theorem hm : 0 < B.m := (B.valid.bounds B.bottom.1).1
theorem hM : B.M < 800 := (B.valid.bounds B.top.1).2
theorem hL : 0 ≤ B.L := prefix_nonneg (fun g => (len_pos B.valid B.scale g).le) _
theorem ht : B.t s ∈ Icc (0:ℝ) B.L :=
  ⟨prefix_nonneg (fun g => (len_pos B.valid B.scale g).le) _,
    clock_mono B.valid B.scale (B.top.2 s.property)⟩

theorem good : Good (B.t s) := B.slide _ (B.ht s)

theorem H_at : B.H (B.t s) = s := climb_at B.valid B.scale B.bottom s.property
theorem H_before {u : ℝ} (hu : u ≤ 0) : B.H u = B.m := climb_before B.valid B.scale hu
theorem H_after {u : ℝ} (hu : B.L ≤ u) : B.H u = B.M :=
  climb_after B.valid B.scale B.bottom B.top hu
theorem H_mono : StrictMonoOn B.H (Icc 0 B.L) := climb_strict B.valid B.scale B.bottom B.top
theorem H_smooth : ContDiff ℝ ∞ B.H := climb_smooth B.valid B.scale _
theorem H_speed {u : ℝ} (hu : u ∈ Icc 0 B.L) (hn : B.H u ∉ S) : 0 < deriv B.H u :=
  climb_speed B.valid B.scale B.bottom B.top hu hn

theorem short' : B.L ≤ 1/16 := B.short
theorem az : 0 < B.a := by unfold a;linarith [B.short']
theorem start : -1 < B.a := by linarith [B.az]
theorem ab : B.a ≤ B.b s := by unfold b;linarith [(B.ht s).2]
theorem bl : B.b s ≤ B.l s := by unfold b a l Slide.left;linarith [(B.ht s).2]
theorem lq : B.l s < 1 := by unfold l Slide.left;linarith [(B.ht s).1]
theorem qr : 1 < B.r s := by unfold r Slide.right;linarith [(B.ht s).2,B.short']
theorem re : B.r s ≤ B.e s := by unfold r Slide.right e d;linarith [(B.ht s).2]
theorem ed : B.e s ≤ B.d := by unfold e;linarith [(B.ht s).1]
theorem last : B.d < 2 := by unfold d;linarith [B.short']
theorem lr : B.l s < B.r s := (B.lq s).trans (B.qr s)
theorem al : B.a ≤ B.l s := (B.ab s).trans (B.bl s)
theorem rd : B.r s ≤ B.d := (B.re s).trans (B.ed s)
theorem centre : B.b s ∈ Ioo (-1:ℝ) 1 :=
  ⟨B.start.trans_le (B.ab s),(B.bl s).trans_lt (B.lq s)⟩

theorem left_length : B.l s = B.b s+B.L-B.t s := by unfold l Slide.left b a;ring
theorem rear_length : B.e s = B.r s+B.L-B.t s := by unfold r Slide.right e d;ring

def high (y : ℝ) := B.H (max y (B.t s))
def lowPart (y : ℝ) := B.H (min y (B.t s))

@[fun_prop] theorem high_smooth : ContDiff ℝ ∞ (B.high s) :=
  climb_start B.valid B.scale B.bottom s.property
@[fun_prop] theorem low_smooth : ContDiff ℝ ∞ (B.lowPart s) :=
  climb_limit B.valid B.scale B.bottom s.property

variable {y : ℝ}

theorem high_at (hy : y ≤ B.t s) : B.high s y = s := by rw [high,max_eq_right hy,B.H_at]
theorem high_in (hy : B.t s ≤ y) : B.high s y = B.H y := by rw [high,max_eq_left hy]
theorem high_end (hy : B.L ≤ y) : B.high s y = B.M := by
  rw [B.high_in s ((B.ht s).2.trans hy),B.H_after hy]
theorem low_at (hy : B.t s ≤ y) : B.lowPart s y = s := by rw [lowPart,min_eq_right hy,B.H_at]
theorem low_in (hy : y ≤ B.t s) : B.lowPart s y = B.H y := by rw [lowPart,min_eq_left hy]
theorem low_start (hy : y ≤ 0) : B.lowPart s y = B.m := by
  rw [B.low_in s (hy.trans (B.ht s).1),B.H_before hy]

end Layout
end Paired
