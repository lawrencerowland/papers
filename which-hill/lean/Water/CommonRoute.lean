import Water.SmallSwerve

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}


open RootRidge (wiggle slide slide_in)
open scoped NNReal

structure Start (r : ℝ) : Prop where
  range : r ∈ Ioo (0:ℝ) 1
  tiny : r^2 ≤ 1/128
  joins : wiggle r = 0
  uphill : MonotoneOn (fun t => raw 0 (4*wiggle t,t^2)) (Icc 0 r)

theorem has_start : ∃ r, Start r := by
  obtain ⟨r,hr,hh,hz,hm⟩ := turn_exists
  exact ⟨r,hr,hh,hz,hm⟩

def shortClock (r t : ℝ) : Plane := (slide t,wiggle (max (min t r) 0))
def lane (p : Plane) : Plane := (quiet p.1 + 4*p.2,p.1)
def track (r t : ℝ) := lane (shortClock r t)
def score (r t : ℝ) := raw 0 (track r t)
def actual (r : ℝ) := Fare.flatten.map.symm ∘ track r

namespace Start

variable (hr : Start r)
include hr

theorem clock_time (t : ℝ) : max (min t r) 0 ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_right ..,max_le ((min_le_right ..).trans hr.range.2.le) zero_le_one⟩

theorem pace : ∃ L, LipschitzOnWith L (track r) times := by
  have h : LipschitzOnWith 1 (fun t => max (min t r) 0) times := by
    exact (((show LipschitzWith 1 (id : ℝ → ℝ) from LipschitzWith.id).min_const r).max_const 0).lipschitzOnWith
  have hs : LipschitzOnWith (max 2 (3*1)) (shortClock r) times :=
    RootRidge.slide_lip.prodMk (RootRidge.wiggle_lip.comp h fun t _ => hr.clock_time t)
  have hi : MapsTo (shortClock r) times frame := by
    intro t ht
    have hh := slide_in ht
    have h' := abs_le.mp (RootRidge.wiggle_in (hr.clock_time t))
    exact in_square ⟨by linarith [hh.1],by linarith [hh.2]⟩
      ⟨by linarith [h'.1],by linarith [h'.2]⟩
  have hl : ContDiff ℝ ∞ lane := by unfold lane quiet west;fun_prop
  obtain ⟨L,hL⟩ := Thread.compact_lip hl frame_compact frame_convex
  exact ⟨_,hL.comp hs hi⟩

omit hr in
theorem first (ht : t ≤ 0) : track r t = (quiet (slide t),slide t) := by
  simp [track,lane,shortClock,max_eq_right ((min_le_left t r).trans ht),wiggle]

theorem last (ht : r ≤ t) : track r t = (quiet (slide t),slide t) := by
  simp [track,lane,shortClock,min_eq_right ht,max_eq_left hr.range.1.le,hr.joins]

theorem middle (ht : t ∈ Icc 0 r) : track r t = (4*wiggle t,t^2) := by
  have hh := (pow_le_pow_left₀ ht.1 ht.2 2).trans hr.tiny
  have hp : 0 ≤ slide t := mul_nonneg ht.1 (abs_nonneg _)
  have hq : quiet (slide t) = 0 := by
    have hi : slide t = t^2 := by rw [slide,abs_of_nonneg ht.1,sq]
    simp [quiet,west,hp,
      smoothTransition.zero_of_nonpos (by linarith : 2*slide t-1 ≤ 0)]
  simp only [track,shortClock,lane,hq,min_eq_left ht.2,max_eq_left ht.1,zero_add]
  rw [slide,abs_of_nonneg ht.1,sq]

theorem walk : Walk (fun t => (track r t).1) (fun t => (track r t).2) := by
  obtain ⟨L,hL⟩ := hr.pace
  have hs : track r (-1) = (-1,-1) := by
    rw [first (by norm_num : (-1:ℝ) ≤ 0),show slide (-1) = -1 by norm_num [slide],
      quiet_left (by norm_num),west_mark]
  have he : track r 1 = (1,1) := by
    rw [hr.last hr.range.2.le,show slide 1 = 1 by norm_num [slide],
      quiet_right zero_le_one,east_mark]
  refine ⟨hL.continuousOn.fst,hL.continuousOn.snd,congrArg Prod.fst hs,congrArg Prod.snd hs,
    congrArg Prod.fst he,congrArg Prod.snd he,?_⟩
  intro t ht
  have hi := footpath.2.2.2.2.2.2 _ (slide_in ht)
  change track r t ∈ strip ×ˢ strip
  rcases le_total t 0 with h|h
  · rw [first h];exact hi
  rcases le_total r t with h'|h'
  · rw [hr.last h'];exact hi
  rw [hr.middle ⟨h,h'⟩]
  have ha := (pow_le_pow_left₀ h h' 2).trans hr.tiny
  have hw : |wiggle t| ≤ t^2 := by
    rw [wiggle,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (abs_sin_le_one _)
  exact ⟨⟨by linarith [(abs_le.mp hw).1],by linarith [(abs_le.mp hw).2]⟩,
    by constructor <;> nlinarith⟩


omit hr in
theorem backward (ht : t ≤ 0) : score r t = level (slide t) := by
  rw [score,first ht,quiet_level]

theorem forward (ht : r ≤ t) : score r t = level (slide t) := by
  rw [score,hr.last ht,quiet_level]

omit hr in
theorem moves : Monotone slide := by
  intro x y h
  unfold slide
  rcases le_total y 0 with hy|hy
  · rw [abs_of_nonpos (h.trans hy),abs_of_nonpos hy]
    nlinarith
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx,abs_of_nonneg hy]
    nlinarith
  exact (mul_nonpos_of_nonpos_of_nonneg hx (abs_nonneg _)).trans
    (mul_nonneg hy (abs_nonneg _))

theorem climb : MonotoneOn (score r) (Icc 0 1) := by
  have h₁ : MonotoneOn (score r) (Icc 0 r) := by
    intro x hx y hy h
    rw [score,score,hr.middle hx,hr.middle hy]
    exact hr.uphill hx hy h
  have h₂ : MonotoneOn (score r) (Icc r 1) := by
    intro x hx y hy h
    rw [hr.forward hx.1,hr.forward hy.1]
    have hs : MapsTo slide (Icc r 1) (Icc (0:ℝ) 1) := by
      intro z hz
      exact ⟨mul_nonneg (hr.range.1.le.trans hz.1) (abs_nonneg _),
        (slide_in (show z ∈ times from ⟨by linarith [hr.range.1,hz.1],hz.2⟩)).2⟩
    exact up_c.monotoneOn (hs hx) (hs hy) (moves h)
  intro x hx y hy h
  rcases le_total r x with h'|h'
  · exact h₂ ⟨h',hx.2⟩ ⟨h'.trans h,hy.2⟩ h
  rcases le_total y r with h''|h''
  · exact h₁ ⟨hx.1,h'⟩ ⟨hy.1,h''⟩ h
  exact (h₁ ⟨hx.1,h'⟩ ⟨hr.range.1.le,le_rfl⟩ h').trans
    (h₂ ⟨le_rfl,hr.range.2.le⟩ ⟨h'',hy.2⟩ h'')

theorem dry (ht : t ∈ times) : 400 ≤ score r t := by
  rcases le_total t 0 with h|h
  · rw [backward h];exact bridge (slide_in ht)
  have hz : score r 0 = 400 := by
    rw [backward le_rfl,show slide 0 = 0 by simp [slide],pass_row]
  exact hz.ge.trans (hr.climb ⟨le_rfl,zero_le_one⟩ ⟨h,ht.2⟩ h)

theorem piece (hx : x ∈ times) (hy : y ∈ times) (h : x ≤ y) :
    max (score r x-score r y) 0 ≤ level (min (slide x) 0)-level (min (slide y) 0) := by
  rcases le_total y 0 with h'|h'
  · rw [backward h',backward (h.trans h')]
    exact tail_drop (slide_in hx) (slide_in hy) (moves h)
  have hi : 0 ≤ slide y := mul_nonneg h' (abs_nonneg _)
  rw [min_eq_right hi]
  rcases le_total x 0 with h''|h''
  · rw [backward h'',min_eq_left (show slide x ≤ 0 from
      mul_nonpos_of_nonpos_of_nonneg h'' (abs_nonneg _)),pass_row]
    exact max_le (sub_le_sub_left (hr.dry hy) _) (sub_nonneg.mpr (bridge (slide_in hx)))
  rw [min_eq_right (show 0 ≤ slide x from mul_nonneg h'' (abs_nonneg _)),sub_self]
  exact max_le (sub_nonpos.mpr (hr.climb ⟨h'',hx.2⟩ ⟨h',hy.2⟩ h)) le_rfl

theorem cost : Within (score r) 400 := by
  intro n τ hm ha hb
  let f := fun i => level (min (slide (τ i)) 0)
  have ht (i : ℕ) (hi : i ≤ n) : τ i ∈ times :=
    ⟨ha ▸ hm (Nat.zero_le i),hb ▸ hm hi⟩
  refine le_trans (b := ∑ i ∈ Finset.range n, (f i - f (i+1))) ?_ ?_
  · apply Finset.sum_le_sum
    intro i hi
    have hu := Finset.mem_range.mp hi
    exact hr.piece (ht i hu.le) (ht _ hu) (hm (Nat.le_succ i))
  rw [Finset.sum_range_sub']
  norm_num [f,ha,hb,slide]

theorem placed :
    Walk (fun t => (actual r t).1) (fun t => (actual r t).2) ∧
    (∃ K, LipschitzOnWith K (actual r) times) ∧
    (∀ t ∈ times, 400 ≤ reference (actual r t)) ∧ Within (reference ∘ actual r) 400 := by
  have he : reference ∘ actual r = score r := by
    rw [reference,SixCases.right le_rfl,Thread.still le_rfl]
    ext t
    change raw 0 (Fare.flatten.map (Fare.flatten.map.symm (track r t))) = _
    rw [Homeomorph.apply_symm_apply];rfl
  obtain ⟨K,hK⟩ := hr.pace
  obtain ⟨L,hL⟩ := Thread.compact_lip Fare.flatten.backward frame_compact frame_convex
  refine ⟨Fare.flatten.flip.walk hr.walk,⟨_,hL.comp hK (fun _ => walk_in hr.walk)⟩,?_,he.symm ▸ hr.cost⟩
  intro t ht
  change 400 ≤ (reference ∘ actual r) t
  rw [he];exact hr.dry ht

end Start
end Water.Track
