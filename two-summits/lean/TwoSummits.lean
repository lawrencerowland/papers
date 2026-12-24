import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
open Set
open scoped ContDiff BigOperators

namespace TwoSummits
/-! Distinct visible summits, identical side views, arbitrary descent.
Horizontal coordinates use one length unit. The viewing strip is the
square [-2,2]². The term with coefficient e is optional. It allows
one fixed finite camera to have exactly the same image as well. -/

def strip : Set ℝ := Icc (-2) 2
def times : Set ℝ := Icc (-1) 1
def dip (y : ℝ) := Real.smoothTransition (1-16*y^2)
def cost (x y : ℝ) := x^2 + 1 - x*y*(3-y^2)
def hill (H c d e x y : ℝ) := H - c*cost x y - d*(1-y^2)^2 - e*dip y
def sky (H c x : ℝ) := H - c*(|x|-1)^2

variable {H c d e x y : ℝ}

theorem smooth (H c d e : ℝ) : ContDiff ℝ ∞ (Function.uncurry (hill H c d e)) := by
  have hd : ContDiff ℝ ∞ dip := Real.smoothTransition.contDiff.comp
    (show ContDiff ℝ ∞ (fun t : ℝ => 1 - 16*t^2) by fun_prop)
  unfold Function.uncurry hill cost
  fun_prop

theorem outside (hy : 1 ≤ 16*y^2) : dip y = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy)

@[simp] theorem middle : dip 0 = 1 := by simp [dip,Real.smoothTransition.one]

@[simp] theorem left (H c d e x : ℝ) :
    hill H c d e x (-1) = H - c*(x+1)^2 := by
  unfold hill cost
  rw [outside (by norm_num : (1:ℝ) ≤ 16*(-1)^2)]
  ring

@[simp] theorem right (H c d e x : ℝ) :
    hill H c d e x 1 = H - c*(x-1)^2 := by
  unfold hill cost
  rw [outside (by norm_num : (1:ℝ) ≤ 16*1^2)]
  ring

theorem cost_lower (x : ℝ) (hy : y ∈ strip) : (|x|-1)^2 ≤ cost x y := by
  unfold cost
  rcases le_total 0 x with hp|hn
  · rw [abs_of_nonneg hp]
    have h := mul_nonneg (mul_nonneg hp (sq_nonneg (1-y)))
      (show 0 ≤ y+2 by linarith [hy.1])
    linarith
  · rw [abs_of_nonpos hn]
    have h := mul_nonneg (mul_nonneg (neg_nonneg.mpr hn) (sq_nonneg (1+y)))
      (show 0 ≤ 2-y by linarith [hy.2])
    linarith

theorem below (H x : ℝ) (hc : 0 < c) (hd : 0 < d) (he : 0 ≤ e) (hy : y ∈ strip) :
    hill H c d e x y ≤ sky H c x := by
  unfold hill sky
  have hs : 0 ≤ dip y := Real.smoothTransition.nonneg _
  linarith [mul_le_mul_of_nonneg_left (cost_lower x hy) hc.le,
    mul_nonneg hd.le (sq_nonneg (1-y^2)),mul_nonneg he hs]

theorem same_sky (H x : ℝ) (hc : 0 < c) (hd : 0 < d) (he : 0 ≤ e) :
    IsGreatest (hill H c d e x '' strip) (sky H c x) := by
  constructor
  · rcases le_total 0 x with hp|hn
    · exact ⟨1, by norm_num [strip], by simp [sky,abs_of_nonneg hp]⟩
    · exact ⟨-1, by norm_num [strip], by rw [left,sky,abs_of_nonpos hn]; ring⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact below _ _ hc hd he hu

theorem same_parallel (H c d e D E a b y : ℝ) :
    (hill H c d e b y - hill H c d e a y)/(b-a) =
    (hill H c D E b y - hill H c D E a y)/(b-a) := by
  unfold hill
  ring

theorem summits (H x : ℝ) (hc : 0 < c) (hd : 0 < d) (he : 0 ≤ e) (hy : y ∈ strip) :
    hill H c d e x y ≤ H ∧
    (hill H c d e x y = H ↔ (x = -1 ∧ y = -1) ∨ (x = 1 ∧ y = 1)) := by
  have hn := mul_nonneg hc.le ((sq_nonneg _).trans (cost_lower x hy))
  have hp := mul_nonneg he (show 0 ≤ dip y from Real.smoothTransition.nonneg _)
  constructor
  · exact (below H x hc hd he hy).trans (sub_le_self _ (mul_nonneg hc.le (sq_nonneg _)))
  constructor
  · intro eq
    have hz : 1 - y^2 = 0 := by
      by_contra h
      unfold hill at eq
      linarith [mul_pos hd (sq_pos_of_ne_zero h)]
    rcases mul_eq_zero.mp (show (y+1)*(y-1) = 0 by nlinarith) with h|h
    · have hy' : y = -1 := by linarith
      rw [hy',left] at eq
      exact Or.inl ⟨by by_contra hh; linarith [mul_pos hc (sq_pos_of_ne_zero
        (show x+1 ≠ 0 by intro h'; apply hh; linarith))], hy'⟩
    · have hy' : y = 1 := by linarith
      rw [hy',right] at eq
      exact Or.inr ⟨by by_contra hh; linarith [mul_pos hc (sq_pos_of_ne_zero
        (show x-1 ≠ 0 by intro h'; apply hh; linarith))], hy'⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> simp

def Walk (X Y : ℝ → ℝ) : Prop :=
  ContinuousOn X times ∧ ContinuousOn Y times ∧
  X (-1) = -1 ∧ Y (-1) = -1 ∧ X 1 = 1 ∧ Y 1 = 1 ∧
  ∀ t ∈ times, X t ∈ strip ∧ Y t ∈ strip

theorem diagonal_walk : Walk id id := by
  refine ⟨continuousOn_id,continuousOn_id,rfl,rfl,rfl,rfl,?_⟩
  intro t ht
  have : t ∈ strip := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact ⟨this,this⟩

theorem forced (H d e : ℝ) (hc : 0 < c) {X Y : ℝ → ℝ} (hw : Walk X Y) :
    ∃ t ∈ times, hill H c d e (X t) (Y t) ≤ H-(c+d+e) := by
  obtain ⟨t,ht,hy⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) hw.2.1
    (show (0:ℝ) ∈ Icc (Y (-1)) (Y 1) by rw [hw.2.2.2.1,hw.2.2.2.2.2.1]; norm_num)
  refine ⟨t,ht,?_⟩
  rw [hy,hill,cost,middle]
  linarith [mul_nonneg hc.le (sq_nonneg (X t))]

theorem diagonal (H c d e t : ℝ) :
    hill H c d e t t = H - (c+d)*(1-t^2)^2 - e*dip t := by
  unfold hill cost
  ring

theorem best_floor (H L : ℝ) (hc : 0 < c) (hd : 0 < d) (he : 0 ≤ e) :
    (∃ X Y, Walk X Y ∧ ∀ t ∈ times, L ≤ hill H c d e (X t) (Y t)) ↔
      L ≤ H-(c+d+e) := by
  constructor
  · rintro ⟨X,Y,hw,h⟩
    obtain ⟨t,ht,hm⟩ := forced H d e hc hw
    exact (h t ht).trans hm
  · intro h
    refine ⟨id,id,diagonal_walk,?_⟩
    intro t ht
    dsimp
    rw [diagonal]
    have hb : 0 ≤ 1-t^2 := by
      nlinarith [mul_nonneg (show 0 ≤ 1+t by linarith [ht.1]) (sub_nonneg.mpr ht.2)]
    have hu : (1-t^2)^2 ≤ 1 := by nlinarith [sq_nonneg t]
    have hu' : dip t ≤ 1 := Real.smoothTransition.le_one _
    linarith [mul_le_mul_of_nonneg_left hu (add_pos hc hd).le, mul_le_mul_of_nonneg_left hu' he]


/-! Total positive descent. Bounding the sum over every ordered finite
partition also treats nonrectifiable walks and paths with infinitely many dips. -/

def Within (g : ℝ → ℝ) (L : ℝ) : Prop :=
  ∀ (n : ℕ) (τ : ℕ → ℝ), Monotone τ → τ 0 = -1 → τ n = 1 →
    ∑ i ∈ Finset.range n, max (g (τ i) - g (τ (i+1))) 0 ≤ L

theorem includes_drop {g : ℝ → ℝ} {L t : ℝ} (h : Within g L) (ht : t ∈ times) :
    g (-1) - g t ≤ L := by
  let τ : ℕ → ℝ := fun n => if n = 0 then -1 else if n = 1 then t else 1
  have hm : Monotone τ := by
    apply monotone_nat_of_le_succ
    intro n
    rcases n with _|(_|n)
    · exact ht.1
    · exact ht.2
    · simp [τ]
  have hz := h 2 τ hm rfl rfl
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,zero_add] at hz
  exact (le_max_left _ _).trans
    ((le_add_of_nonneg_right (le_max_right _ _)).trans hz)

def traverse (H c d e t : ℝ) := hill H c d e t t

theorem away (H : ℝ) (hc : 0 < c) (hd : 0 < d) (he : 0 ≤ e)
    {a b : ℝ} (_ha : a ∈ times) (hb : b ∈ times) (h : a^2 ≤ b^2) :
    traverse H c d e a ≤ traverse H c d e b := by
  have hn : 0 ≤ 1-b^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1+b by linarith [hb.1]) (sub_nonneg.mpr hb.2)]
  have hh : (1-b^2)^2 ≤ (1-a^2)^2 :=
    pow_le_pow_left₀ hn (by linarith) 2
  have hu : dip b ≤ dip a := Real.smoothTransition.monotone (by linarith)
  rw [traverse,traverse,diagonal,diagonal]
  linarith [mul_le_mul_of_nonneg_left hh (add_pos hc hd).le,mul_le_mul_of_nonneg_left hu he]

theorem one_step (H : ℝ) (hc : 0 < c) (hd : 0 < d) (he : 0 ≤ e)
    {a b : ℝ} (ha : a ∈ times) (hb : b ∈ times) (hab : a ≤ b) :
    max (traverse H c d e a - traverse H c d e b) 0 ≤
    traverse H c d e (min a 0) - traverse H c d e (min b 0) := by
  have h0 : (0:ℝ) ∈ times := by norm_num [times]
  rcases le_total b 0 with h|h
  · rw [min_eq_left (hab.trans h),min_eq_left h]
    exact max_le le_rfl (sub_nonneg.mpr (away H hc hd he hb ha (by nlinarith)))
  rw [min_eq_right h]
  rcases le_total a 0 with hl|hl
  · rw [min_eq_left hl]
    exact max_le (sub_le_sub_left (away H hc hd he h0 hb (by nlinarith)) _)
      (sub_nonneg.mpr (away H hc hd he h0 ha (by nlinarith)))
  · rw [min_eq_right hl, sub_self]
    exact max_le (sub_nonpos.mpr (away H hc hd he ha hb (by nlinarith))) le_rfl

theorem optimal_diagonal (H : ℝ) (hc : 0 < c) (hd : 0 < d) (he : 0 ≤ e) :
    Within (traverse H c d e) (c+d+e) := by
  intro n τ hm ha hb
  let f := fun i => traverse H c d e (min (τ i) 0)
  have hr (i : ℕ) (hi : i ≤ n) : τ i ∈ times :=
    ⟨ha ▸ hm (Nat.zero_le i),hb ▸ hm hi⟩
  refine le_trans (b := ∑ i ∈ Finset.range n, (f i - f (i+1))) ?_ ?_
  · apply Finset.sum_le_sum
    intro i hi
    have ht := Finset.mem_range.mp hi
    exact one_step H hc hd he (hr i ht.le) (hr (i+1) ht) (hm (Nat.le_succ i))
  · rw [Finset.sum_range_sub']
    dsimp [f,traverse]
    rw [ha,hb,min_eq_left (by norm_num : (-1:ℝ) ≤ 0),min_eq_right zero_le_one,
      left,diagonal,middle]
    linarith

/-- Exact equivalence, including attainability, for total descent. -/
theorem least_descent (H L : ℝ) (hc : 0 < c) (hd : 0 < d) (he : 0 ≤ e) :
    (∃ X Y, Walk X Y ∧ Within (fun t => hill H c d e (X t) (Y t)) L) ↔
      c+d+e ≤ L := by
  constructor
  · rintro ⟨X,Y,hw,h⟩
    obtain ⟨t,ht,hm⟩ := forced H d e hc hw
    have h' := includes_drop h ht
    rw [hw.2.2.1,hw.2.2.2.1,left] at h'
    linarith
  · intro h
    exact ⟨id,id,diagonal_walk,fun n τ hm ha hb =>
      (optimal_diagonal H hc hd he n τ hm ha hb).trans h⟩



/-! No lower local summits, even relative to the boundary of the square.
Away from the curve x = crest(y) a small improvement in x is possible.
On the curve, moving |y| towards 1 gives the improvement. -/
open Filter Topology

def crest (y : ℝ) : ℝ := y*(3-y^2)/2

theorem crest_mem (hy : y ∈ strip) : crest y ∈ strip := by
  unfold crest
  constructor
  · linarith [mul_nonneg (sq_nonneg (1+y)) (sub_nonneg.mpr hy.2)]
  · linarith [mul_nonneg (sq_nonneg (1-y)) (show 0 ≤ 2+y by linarith [hy.1])]

theorem complete_square (H c d e x y : ℝ) :
    hill H c d e x y =
    H - c*(x-crest y)^2 - (d + c*(4-y^2)/4)*(1-y^2)^2 - e*dip y := by
  unfold hill cost crest
  ring

theorem along_crest (H c d e y : ℝ) :
    hill H c d e (crest y) y =
    H - (d + c*(4-y^2)/4)*(1-y^2)^2 - e*dip y := by
  rw [complete_square]
  ring

theorem smaller_loss {a b : ℝ} (hc : 0 < c) (hd : 8*c ≤ d) (ha : a ≤ 4)
    (hm : (a < b ∧ b ≤ 1) ∨ (1 ≤ b ∧ b < a)) :
    (d+c*(4-b)/4)*(1-b)^2 < (d+c*(4-a)/4)*(1-a)^2 := by
  have hΔ : 0 < (1-a)^2-(1-b)^2 := by
    rcases hm with ⟨h,k⟩|⟨h,k⟩
    · linarith [mul_pos (sub_pos.mpr h) (show 0 < 2-a-b by linarith)]
    · linarith [mul_pos (sub_pos.mpr k) (show 0 < a+b-2 by linarith)]
  have hsmall : (a-b)*(1-b)^2 ≤ 3*((1-a)^2-(1-b)^2) := by
    rcases hm with ⟨h,k⟩|⟨h,k⟩
    · linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (sq_nonneg (1-b))]
    · have hb : (1-b)^2 ≤ 3*(a+b-2) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 4-b by linarith)]
      linarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr k.le)]
  linarith [mul_le_mul_of_nonneg_left hsmall hc.le,
    mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr ha)) hΔ.le,
    mul_pos (show 0 < d-3*c/4 by linarith) hΔ]

theorem crest_better (H : ℝ) (hc : 0 < c) (hd : 8*c ≤ d) (he : 0 ≤ e)
    (hy : y ∈ strip) {z : ℝ}
    (hm : (y^2 < z^2 ∧ z^2 ≤ 1) ∨ (1 ≤ z^2 ∧ z^2 < y^2)) :
    hill H c d e (crest y) y < hill H c d e (crest z) z := by
  have hu : y^2 ≤ 4 := by
    nlinarith [mul_nonneg (show 0 ≤ y+2 by linarith [hy.1]) (sub_nonneg.mpr hy.2)]
  have hb : dip z ≤ dip y := by
    rcases hm with ⟨h,k⟩|⟨h,k⟩
    · exact Real.smoothTransition.monotone (by linarith)
    · rw [outside (show 1 ≤ 16*z^2 by linarith),outside (show 1 ≤ 16*y^2 by linarith)]
  rw [along_crest,along_crest]
  linarith [smaller_loss hc hd hu hm, mul_le_mul_of_nonneg_left hb he]

theorem nearby {s : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h : IsLocalMaxOn f s p) (g : ℝ → ℝ × ℝ) (hg : Continuous g) (h0 : g 0 = p)
    (hmem : ∀ t ∈ Ioo (0:ℝ) 1, g t ∈ s) :
    ∃ t ∈ Ioo (0:ℝ) 1, f (g t) ≤ f p := by
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hl : Tendsto g (𝓝[>] (0:ℝ)) (𝓝[s] p) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · rw [← h0]
      exact hg.continuousAt.continuousWithinAt
    · exact ht.mono hmem
  exact (ht.and (hl.eventually (show ∀ᶠ q in 𝓝[s] p, f q ≤ f p from h))).exists

theorem blend_mem {a b t : ℝ} (ha : a ∈ strip) (hb : b ∈ strip)
    (ht : t ∈ Ioo (0:ℝ) 1) : (1-t)*a+t*b ∈ strip := by
  have ht' := sub_nonneg.mpr ht.2.le
  constructor
  · linarith [mul_le_mul_of_nonneg_left ha.1 ht',mul_le_mul_of_nonneg_left hb.1 ht.1.le]
  · linarith [mul_le_mul_of_nonneg_left ha.2 ht',mul_le_mul_of_nonneg_left hb.2 ht.1.le]

theorem max_on_crest (H d e : ℝ) (hc : 0 < c) (hx : x ∈ strip) (hy : y ∈ strip)
    (h : IsLocalMaxOn (Function.uncurry (hill H c d e)) (strip ×ˢ strip) (x,y)) :
    x = crest y := by
  obtain ⟨t,ht,hle⟩ := nearby h (fun t => ((1-t)*x+t*crest y,y))
    (by fun_prop) (by simp) (fun _ hu => ⟨blend_mem hx (crest_mem hy) hu,hy⟩)
  change hill H c d e ((1-t)*x+t*crest y) y ≤ hill H c d e x y at hle
  rw [complete_square,complete_square H c d e x y] at hle
  by_contra hn
  have hq : 0 < 1-(1-t)^2 := by nlinarith [ht.1,ht.2]
  linarith [mul_pos (mul_pos hc hq) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))]

theorem toward_one {w t : ℝ} (hw : 0 ≤ w) (hn : w ≠ 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    (w^2 < ((1-t)*w+t)^2 ∧ ((1-t)*w+t)^2 ≤ 1) ∨
    (1 ≤ ((1-t)*w+t)^2 ∧ ((1-t)*w+t)^2 < w^2) := by
  have hq : 0 < 1-t := sub_pos.mpr ht.2
  have hp : 0 ≤ (1-t)*w+t := add_nonneg (mul_nonneg hq.le hw) ht.1.le
  rcases lt_or_gt_of_ne hn with h|h
  · have ha : w < (1-t)*w+t := by linarith [mul_pos ht.1 (sub_pos.mpr h)]
    have hb : (1-t)*w+t ≤ 1 := by linarith [mul_pos hq (sub_pos.mpr h)]
    exact Or.inl ⟨(sq_lt_sq₀ hw hp).mpr ha,by simpa using pow_le_pow_left₀ hp hb 2⟩
  · have ha : (1-t)*w+t < w := by linarith [mul_pos ht.1 (sub_pos.mpr h)]
    have hb : 1 ≤ (1-t)*w+t := by linarith [mul_pos hq (sub_pos.mpr h)]
    exact Or.inr ⟨by simpa using pow_le_pow_left₀ zero_le_one hb 2,(sq_lt_sq₀ hp hw).mpr ha⟩

theorem max_height (H : ℝ) (hc : 0 < c) (hd : 8*c ≤ d) (he : 0 ≤ e)
    (hx : x ∈ strip) (hy : y ∈ strip)
    (h : IsLocalMaxOn (Function.uncurry (hill H c d e)) (strip ×ˢ strip) (x,y)) :
    hill H c d e x y = H := by
  have hx' := max_on_crest H d e hc hx hy h
  subst x
  have hs : ∃ s : ℝ, s ∈ strip ∧ s^2 = 1 ∧ s*|y| = y := by
    rcases le_total 0 y with hy'|hy'
    · exact ⟨1,by norm_num [strip],by norm_num,by rw [abs_of_nonneg hy',one_mul]⟩
    · exact ⟨-1,by norm_num [strip],by norm_num,by rw [abs_of_nonpos hy']; ring⟩
  obtain ⟨s,hmem,hsq,hsy⟩ := hs
  let z := fun t : ℝ => (1-t)*y+t*s
  have hz : ∀ t ∈ Ioo (0:ℝ) 1, z t ∈ strip := fun _ ht => blend_mem hy hmem ht
  obtain ⟨t,ht,hle⟩ := nearby h (fun t => (crest (z t), z t))
    (by unfold z crest; fun_prop) (by simp [z]) (fun u hu => ⟨crest_mem (hz u hu),hz u hu⟩)
  change hill H c d e (crest (z t)) (z t) ≤ hill H c d e (crest y) y at hle
  by_cases hn : |y| = 1
  · have hsq' : y^2 = 1 := by rw [← sq_abs,hn]; norm_num
    rw [along_crest, outside (show 1 ≤ 16*y^2 by linarith),hsq']
    ring
  · have hv : (z t)^2 = ((1-t)*|y|+t)^2 := by
      have hzt : z t = s*((1-t)*|y|+t) := by
        unfold z
        linarith [congrArg (fun q : ℝ => (t-1)*q) hsy]
      rw [hzt,mul_pow,hsq,one_mul]
    have step := toward_one (abs_nonneg y) hn ht
    rw [sq_abs,← hv] at step
    exact ((crest_better H hc hd he hy step).not_ge hle).elim

/-- No other local maxima, including on the boundary of the square. -/
theorem only_two (H : ℝ) (hc : 0 < c) (hd : 8*c ≤ d) (he : 0 ≤ e)
    (hx : x ∈ strip) (hy : y ∈ strip) :
    IsLocalMaxOn (Function.uncurry (hill H c d e)) (strip ×ˢ strip) (x,y) ↔
    (x = -1 ∧ y = -1) ∨ (x = 1 ∧ y = 1) := by
  have hd' : 0 < d := by linarith
  rw [← (summits H x hc hd' he hy).2]
  refine ⟨max_height H hc hd he hx hy,?_⟩
  intro h
  apply IsMaxOn.localize
  rw [isMaxOn_iff]
  rintro ⟨a,b⟩ hb
  change hill H c d e a b ≤ hill H c d e x y
  rw [h]
  exact (summits H a hc hd' he hb.2).1


/-! A finite eye at (A,-F,E) facing positive y. For a pixel (u,v), the
point on its ray at depth y is (A+u*(F+y), y, E+v*(F+y)). We keep all
rays meeting the closed solid below the surface, including tangent rays. -/

def hits (H c d e A F E : ℝ) (p : ℝ × ℝ) (t : ℝ) : Prop :=
  t ∈ strip ∧ A + p.1*(F+t) ∈ strip ∧
  E + p.2*(F+t) ≤ hill H c d e (A+p.1*(F+t)) t

def picture (H c d e A F E : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ y, hits H c d e A F E p y}

def front (H c d e A F E : ℝ) (p : ℝ × ℝ) (y : ℝ) : Prop :=
  hits H c d e A F E p y ∧ ∀ z < y, ¬hits H c d e A F E p z

variable {A F E u v k : ℝ}


/-- Every occupied pixel actually has a unique first contact. -/
theorem first_contact (H c d e A F E : ℝ) (p : ℝ × ℝ) :
    p ∈ picture H c d e A F E ↔ ∃! t, front H c d e A F E p t := by
  constructor
  · rintro ⟨t,ht⟩
    let S := {y | hits H c d e A F E p y}
    have hclosed : IsClosed S := by
      let X := fun y : ℝ => A+p.1*(F+y)
      have hX : Continuous X := by unfold X; fun_prop
      have hh := (smooth H c d e).continuous.comp
        (hX.prodMk (show Continuous (id : ℝ → ℝ) from continuous_id))
      have hv : Continuous (fun y : ℝ => E+p.2*(F+y)) := by fun_prop
      have closed : IsClosed strip := isClosed_Icc
      exact closed.inter ((closed.preimage hX).inter (isClosed_le hv hh))
    have hcmp : IsCompact S :=
      (show IsCompact strip from isCompact_Icc).of_isClosed_subset hclosed (fun _ h => h.1)
    obtain ⟨z,hz,hle⟩ := hcmp.exists_isMinOn (show S.Nonempty from ⟨t,ht⟩) continuousOn_id
    have hmin : ∀ u ∈ S, z ≤ u := isMinOn_iff.mp hle
    refine ⟨z, ⟨hz,fun u hu h => (hmin u h).not_gt hu⟩, ?_⟩
    intro w hw
    exact le_antisymm (not_lt.mp (fun h => hw.2 z h hz)) (hmin w hw.1)
  · rintro ⟨t,ht,_⟩
    exact ⟨t,ht.1⟩

/-- The starting terrain already lies a definite amount below the
near parabola throughout the strip where the extra depression acts. -/
theorem margin (H : ℝ) (hc : 0 < c) (hd : 8*c ≤ d) (he : 0 ≤ e)
    (hx : x ∈ strip) (hy : 16*y^2 < 1) :
    hill H c d e x y ≤ H - c*((x+1)^2 + 3/2) := by
  have hy₁ : -(1/4) < y := by nlinarith
  have hy₂ : y < 1/4 := by nlinarith
  have ha : -3/4 ≤ y*(3-y^2) := by
    nlinarith [mul_nonneg (show 0 ≤ y+1/4 by linarith)
      (show 0 ≤ 3-y^2 by linarith),sq_nonneg y]
  have hb : y*(3-y^2) ≤ 3/4 := by
    nlinarith [mul_nonneg (show 0 ≤ 1/4-y by linarith)
      (show 0 ≤ 3-y^2 by linarith),sq_nonneg y]
  have h1 : x*(2+y*(3-y^2)) ≤ 11/2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2)
      (show 0 ≤ 2+y*(3-y^2) by linarith)]
  have h2 : (15/16 : ℝ)^2 ≤ (1-y^2)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) _
  have h3 : (x+1)^2+3/2 ≤ cost x y + 8*(1-y^2)^2 := by
    unfold cost
    linarith
  unfold hill
  linarith [mul_le_mul_of_nonneg_left h3 hc.le,
    mul_le_mul_of_nonneg_right hd (sq_nonneg (1-y^2)),
    mul_nonneg he (show 0 ≤ dip y from Real.smoothTransition.nonneg _)]

/-- A ray meeting the variable part has already passed strictly inside
the common terrain at y = -1. This is stronger than comparing silhouettes. -/
theorem screened (hc : 0 < c) (hd : 8*c ≤ d) (he : 0 ≤ e)
    (hA : A ∈ strip) (hF : 2 < F) (hdist : (A+1)^2 ≤ F-1) (hE : E ≤ H)
    (hy : 16*y^2 < 1) (hx : A+u*(F+y) ∈ strip)
    (hz : E+v*(F+y) ≤ hill H c d e (A+u*(F+y)) y) :
    A+u*(F-1) ∈ strip ∧ E+v*(F-1) < H-c*(A+u*(F-1)+1)^2 := by
  have hy₁ : -(1/4) < y := by nlinarith
  have hy₂ : y < 1/4 := by nlinarith
  have ht : 0 < F+y := by linarith
  have hs : 0 < F-1 := by linarith
  have hw : 0 < 1+y := by linarith
  constructor
  · constructor
    · apply le_of_mul_le_mul_left _ ht
      linarith [mul_le_mul_of_nonneg_left hx.1 hs.le, mul_le_mul_of_nonneg_left hA.1 hw.le]
    · apply le_of_mul_le_mul_left _ ht
      linarith [mul_le_mul_of_nonneg_left hx.2 hs.le, mul_le_mul_of_nonneg_left hA.2 hw.le]
  · have hm := hz.trans (margin H hc hd he hx hy)
    have hmix : (F+y)*(A+u*(F-1)+1)^2 ≤
        (F-1)*(A+u*(F+y)+1)^2 + (1+y)*(A+1)^2 := by
      linarith [mul_nonneg (mul_nonneg (mul_nonneg ht.le hs.le) hw.le) (sq_nonneg u)]
    have hslack : (1+y)*(A+1)^2 < (F-1)*(3/2) :=
      (mul_le_mul_of_nonneg_left hdist hw.le).trans_lt (by
        linarith [mul_pos hs (show 0 < 1/2-y by linarith)])
    apply lt_of_mul_lt_mul_left _ ht.le
    have hfinal : (F+y)*(A+u*(F-1)+1)^2 <
        (F-1)*((A+u*(F+y)+1)^2+3/2) := by linarith
    linarith [mul_le_mul_of_nonneg_left hm hs.le,
      mul_lt_mul_of_pos_left hfinal hc, mul_le_mul_of_nonneg_left hE hw.le]

/-- Replacing the extra depression preserves every previously occupied
ray, either at its own depth, or already at the foreground rim. -/
theorem cover (hc : 0 < c) (hd : 8*c ≤ d) (he : 0 ≤ e)
    (hA : A ∈ strip) (hF : 2 < F) (hdist : (A+1)^2 ≤ F-1) (hE : E ≤ H)
    (k : ℝ) {p : ℝ × ℝ} (h : hits H c d e A F E p y) :
    hits H c d k A F E p y ∨
    (-1 < y ∧ ∀ b, hits H c d b A F E p (-1)) := by
  rcases h with ⟨ht,hx,hz⟩
  rcases lt_or_ge (16*y^2) 1 with hy|hy
  · obtain ⟨hw,hv⟩ := screened hc hd he hA hF hdist hE hy hx hz
    right
    refine ⟨by nlinarith, fun b => ⟨by norm_num [strip],?_,?_⟩⟩
    · simpa [sub_eq_add_neg] using hw
    · rw [left]
      simpa [sub_eq_add_neg] using hv.le
  · left
    refine ⟨ht,hx,?_⟩
    simpa [hill,outside hy] using hz

theorem included (hc : 0 < c) (hd : 8*c ≤ d) (he : 0 ≤ e)
    (hA : A ∈ strip) (hF : 2 < F) (hdist : (A+1)^2 ≤ F-1) (hE : E ≤ H)
    (k : ℝ) : picture H c d e A F E ⊆ picture H c d k A F E := by
  rintro p ⟨t,ht⟩
  rcases cover hc hd he hA hF hdist hE k ht with h|h
  · exact ⟨t,h⟩
  · exact ⟨-1,h.2 k⟩

/-- The entire projected solid is fixed, for a family of finite cameras. -/
theorem same_picture (hc : 0 < c) (hd : 8*c ≤ d) (he : 0 ≤ e) (hk : 0 ≤ k)
    (hA : A ∈ strip) (hF : 2 < F) (hdist : (A+1)^2 ≤ F-1) (hE : E ≤ H) :
    picture H c d e A F E = picture H c d k A F E :=
  Subset.antisymm (included hc hd he hA hF hdist hE k) (included hc hd hk hA hF hdist hE e)

theorem front_kept (hc : 0 < c) (hd : 8*c ≤ d) (he : 0 ≤ e) (hk : 0 ≤ k)
    (hA : A ∈ strip) (hF : 2 < F) (hdist : (A+1)^2 ≤ F-1) (hE : E ≤ H)
    {p : ℝ × ℝ} (h : front H c d e A F E p y) :
    front H c d k A F E p y := by
  constructor
  · rcases cover hc hd he hA hF hdist hE k h.1 with hn|hn
    · exact hn
    · exact (h.2 (-1) hn.1 (hn.2 e)).elim
  · intro z hz hzh
    rcases cover hc hd hk hA hF hdist hE e hzh with hn|hn
    · exact h.2 z hz hn
    · exact h.2 (-1) (hn.1.trans hz) (hn.2 e)

/-- Even the relation giving the depth of first contact is unchanged. -/
theorem same_front (hc : 0 < c) (hd : 8*c ≤ d) (he : 0 ≤ e) (hk : 0 ≤ k)
    (hA : A ∈ strip) (hF : 2 < F) (hdist : (A+1)^2 ≤ F-1) (hE : E ≤ H)
    (p : ℝ × ℝ) (t : ℝ) :
    front H c d e A F E p t ↔ front H c d k A F E p t :=
  ⟨front_kept hc hd he hk hA hF hdist hE,front_kept hc hd hk he hA hF hdist hE⟩


/-! If E = H both summits are genuinely visible on the horizon.
No pixel with v > 0 is occupied. At v = 0 the only two rays meeting
terrain are distinct and their first contacts are precisely the summits. -/

theorem no_higher_pixel (hc : 0 < c) (hd : 0 < d) (he : 0 ≤ e)
    (hF : 2 < F) (h : (u,v) ∈ picture H c d e A F H) : v ≤ 0 := by
  obtain ⟨y,hy,_,hz⟩ := h
  dsimp at hz
  by_contra! hv
  linarith [mul_pos hv (show 0 < F+y by linarith [hy.1]),
    (summits H (A+u*(F+y)) hc hd he hy).1]

theorem separate_pixels (hA : A ∈ strip) (hF : 2 < F) :
    (-1-A)/(F-1) < (1-A)/(F+1) := by
  rw [div_lt_div_iff₀ (show 0 < F-1 by linarith) (show 0 < F+1 by linarith)]
  linarith [hA.1]

theorem level_hits (H A : ℝ) (hc : 0 < c) (hd : 0 < d) (he : 0 ≤ e)
    (hF : 2 < F) (u t : ℝ) :
    hits H c d e A F H (u,0) t ↔
    (u = (-1-A)/(F-1) ∧ t = -1) ∨ (u = (1-A)/(F+1) ∧ t = 1) := by
  have hp : F-1 ≠ 0 := by linarith
  have hq : F+1 ≠ 0 := by linarith
  constructor
  · rintro ⟨hy,_,hz⟩
    simp only [zero_mul,add_zero] at hz
    have hs := summits H (A+u*(F+t)) hc hd he hy
    rcases hs.2.mp (le_antisymm hs.1 hz) with ⟨hx,rfl⟩|⟨hx,rfl⟩
    · exact Or.inl ⟨(eq_div_iff hp).mpr (by linarith),rfl⟩
    · exact Or.inr ⟨(eq_div_iff hq).mpr (by linarith),rfl⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · have hx : A + (-1-A)/(F-1)*(F+(-1)) = -1 := by
        rw [← sub_eq_add_neg,div_mul_cancel₀ _ hp]; ring
      simp only [hits, hx, left, zero_mul, add_zero]
      norm_num [strip]
    · have hx : A + (1-A)/(F+1)*(F+1) = 1 := by
        rw [div_mul_cancel₀ _ hq]; ring
      simp only [hits, hx, right, zero_mul, add_zero]
      norm_num [strip]

theorem visible_peaks (H : ℝ) (hc : 0 < c) (hd : 0 < d) (he : 0 ≤ e)
    (hA : A ∈ strip) (hF : 2 < F) :
    front H c d e A F H ((-1-A)/(F-1),0) (-1) ∧
    front H c d e A F H ((1-A)/(F+1),0) 1 ∧
    ∀ u, (u,0) ∈ picture H c d e A F H ↔
        u = (-1-A)/(F-1) ∨ u = (1-A)/(F+1) := by
  have hh := level_hits H A hc hd he hF
  refine ⟨⟨(hh _ _).2 (Or.inl ⟨rfl,rfl⟩),?_⟩,
    ⟨(hh _ _).2 (Or.inr ⟨rfl,rfl⟩),?_⟩,?_⟩
  · intro z hz h
    rcases (hh _ _).1 h with h|h <;> linarith [h.2]
  · intro z hz h
    rcases (hh _ _).1 h with h|h
    · exact (separate_pixels hA hF).ne h.1.symm
    · linarith [h.2]
  · intro u
    constructor
    · rintro ⟨t,ht⟩
      rcases (hh _ _).1 ht with h|h
      · exact Or.inl h.1
      · exact Or.inr h.1
    · rintro (rfl|rfl)
      · exact ⟨-1,(hh _ _).2 (Or.inl ⟨rfl,rfl⟩)⟩
      · exact ⟨1,(hh _ _).2 (Or.inr ⟨rfl,rfl⟩)⟩


/-- In kilometres, 800 m summits. The lowest total descents are 90 m
and 440 m. Every centred camera at distance 3 with eye elevation at most
800 m has identical projections, including at the height of the summits. -/
theorem example_pair :
    let H : ℝ := 800/1000
    let c : ℝ := 10/1000
    let d : ℝ := 80/1000
    let k : ℝ := 350/1000
    (∀ E ≤ H, picture H c d 0 0 3 E = picture H c d k 0 3 E) ∧
    (∀ E ≤ H, ∀ p t, front H c d 0 0 3 E p t ↔ front H c d k 0 3 E p t) ∧
    (∀ L, (∃ X Y, Walk X Y ∧ Within (fun t => hill H c d 0 (X t) (Y t)) L)
      ↔ 90/1000 ≤ L) ∧
    (∀ L, (∃ X Y, Walk X Y ∧ Within (fun t => hill H c d k (X t) (Y t)) L)
      ↔ 440/1000 ≤ L) := by
  intro H c d k
  have hc : 0 < c := by norm_num [c]
  have hd : 0 < d := by norm_num [d]
  have hd' : 8*c ≤ d := by norm_num [c,d]
  have hk : 0 ≤ k := by norm_num [k]
  have ha : (0:ℝ) ∈ strip := by norm_num [strip]
  have hf : (2:ℝ) < 3 := by norm_num
  have hdist : ((0:ℝ)+1)^2 ≤ 3-1 := by norm_num
  refine ⟨fun _ hE => same_picture hc hd' le_rfl hk ha hf hdist hE,
    fun _ hE => same_front hc hd' le_rfl hk ha hf hdist hE,fun L => ?_,fun L => ?_⟩
  · rw [least_descent H L hc hd le_rfl]; norm_num [c,d]
  · rw [least_descent H L hc hd hk]; norm_num [c,d,k]

end TwoSummits
