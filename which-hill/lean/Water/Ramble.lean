import Water.Crestwise

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Ramble
open Paired Paired.Sard Last RowLaw
open Thread (optimum)

local notation "S" => Real.smoothTransition
variable {u : RowLaw} {x y r t : ℝ} {A : ℝ → ℝ}

/-! The same splice works for a continuous approach of arbitrary
length. When the walker can approach on the centre line the clock
below makes the path smooth, pausing to all orders at the splice. -/

structure Join (u : RowLaw) (A : ℝ → ℝ) (r : ℝ) : Prop where
  bounds : r ∈ Ioo (0:ℝ) 1
  meets : u.centre r = 0
  beginAt : A 0 = 0
  endAt : A r = 0
  follows : Continuous A
  within : ∀ t, A t ∈ strip
  climbs : MonotoneOn (fun y => u.bank (A y,y)) (Icc 0 r)

def out (r t : ℝ) := r+(1-r)*S t
def along (r t : ℝ) := out r t - (r+1)*S (-t)
def acrossAt (u : RowLaw) (A : ℝ → ℝ) (r y : ℝ) :=
  (west y + u.centre (max r y)) + A (min r (max 0 y))
def route (u : RowLaw) (A : ℝ → ℝ) (r t : ℝ) := (acrossAt u A r (along r t),along r t)
def routeLevel (u : RowLaw) (A : ℝ → ℝ) (r y : ℝ) := u.bank (acrossAt u A r y,y)

variable (hr : Join u A r)
namespace Join
include hr

theorem out_ge (t : ℝ) : r ≤ out r t := le_add_of_nonneg_right
  (mul_nonneg (sub_nonneg.mpr hr.bounds.2.le) (smoothTransition.nonneg _))

theorem max_out (t : ℝ) : max r (along r t) = out r t := by
  unfold along
  rcases le_total t 0 with h|h
  · have ho : out r t = r := by
      rw [out,smoothTransition.zero_of_nonpos h,mul_zero,add_zero]
    rw [ho,max_eq_left (sub_le_self _ (mul_nonneg (by linarith [hr.bounds.1])
      (smoothTransition.nonneg _)))]
  rw [smoothTransition.zero_of_nonpos (neg_nonpos.mpr h),mul_zero,sub_zero,
    max_eq_right (hr.out_ge _)]

theorem progress : Monotone (along r) := by
  intro s t h
  unfold along out
  exact sub_le_sub (add_le_add_left
    (mul_le_mul_of_nonneg_left (smoothTransition.monotone h)
      (sub_nonneg.mpr hr.bounds.2.le)) _) (mul_le_mul_of_nonneg_left
        (smoothTransition.monotone (neg_le_neg h)) (by linarith [hr.bounds.1]))

omit hr in
theorem start (r : ℝ) : along r (-1) = -1 := by
  simp [along,out]

omit hr in
theorem stop (r : ℝ) : along r 1 = 1 := by
  simp [along,out]

theorem bounds_along (ht : t ∈ times) : along r t ∈ times :=
  ⟨(start r).symm.trans_le (hr.progress ht.1),(hr.progress ht.2).trans_eq (stop r)⟩

theorem left (hy : y ≤ 0) : acrossAt u A r y = west y := by
  rw [acrossAt,max_eq_left (hy.trans hr.bounds.1.le),hr.meets,add_zero,max_eq_left hy,min_eq_right hr.bounds.1.le,hr.beginAt,add_zero]

theorem middle (hy : y ∈ Icc 0 r) : acrossAt u A r y = A y := by
  rw [acrossAt,west,smoothTransition.zero_of_nonpos (by linarith [hy.1] : -2*y ≤ 0),
    neg_zero,max_eq_left hy.2,hr.meets,add_zero,max_eq_right hy.1,min_eq_right hy.2,zero_add]

theorem right (hy : r ≤ y) : acrossAt u A r y = u.centre y := by
  rw [acrossAt,west,smoothTransition.zero_of_nonpos
    (by linarith [hr.bounds.1] : -2*y ≤ 0),neg_zero,max_eq_right hy,zero_add,
    min_eq_left (hy.trans (le_max_right _ _)),hr.endAt,add_zero]

theorem low_side (hy : y ≤ 0) : routeLevel u A r y = level y := by
  rw [routeLevel,hr.left hy,bank,west_top _ hy]

theorem high_side (hy : r ≤ y) : routeLevel u A r y = level y := by
  rw [routeLevel,hr.right hy,← RowLaw.row,bank,east_top _ (hr.bounds.1.le.trans hy)]

theorem rising : MonotoneOn (routeLevel u A r) (Icc 0 1) := by
  have hm : MonotoneOn (routeLevel u A r) (Icc 0 r) := by
    intro x hx y hy h
    rw [routeLevel,routeLevel,hr.middle hx,hr.middle hy]
    exact hr.climbs hx hy h
  have hn : MonotoneOn (routeLevel u A r) (Icc r 1) := by
    intro x hx y hy h
    rw [hr.high_side hx.1,hr.high_side hy.1]
    exact up_c.monotoneOn ⟨hr.bounds.1.le.trans hx.1,hx.2⟩
      ⟨hr.bounds.1.le.trans hy.1,hy.2⟩ h
  intro x hx y hy h
  rcases le_total y r with he|he
  · exact hm ⟨hx.1,h.trans he⟩ ⟨hy.1,he⟩ h
  rcases le_total r x with hf|hf
  · exact hn ⟨hf,hx.2⟩ ⟨he,hy.2⟩ h
  exact (hm ⟨hx.1,hf⟩ (right_mem_Icc.mpr hr.bounds.1.le) hf).trans
    (hn (left_mem_Icc.mpr hr.bounds.2.le) ⟨he,hy.2⟩ he)

theorem above (hy : y ∈ times) : 400 ≤ routeLevel u A r y := by
  rcases le_total y 0 with he|he
  · rw [hr.low_side he]
    exact bridge hy
  have h := hr.rising (left_mem_Icc.mpr zero_le_one) ⟨he,hy.2⟩ he
  rwa [hr.low_side le_rfl,pass_row] at h

theorem paid (hx : x ∈ times) (hy : y ∈ times) (h : x ≤ y) :
    max (routeLevel u A r x-routeLevel u A r y) 0 ≤ level (min x 0)-level (min y 0) := by
  rcases le_total y 0 with he|he
  · rw [hr.low_side he,hr.low_side (h.trans he)]
    exact tail_drop hx hy h
  rw [min_eq_right he]
  rcases le_total x 0 with hf|hf
  · rw [hr.low_side hf,min_eq_left hf,pass_row]
    exact max_le (sub_le_sub_left (hr.above hy) _) (sub_nonneg.mpr (bridge hx))
  rw [min_eq_right hf,sub_self]
  exact max_le (sub_nonpos.mpr (hr.rising ⟨hf,hx.2⟩ ⟨he,hy.2⟩ h)) le_rfl


theorem central : ContDiff ℝ ∞ (fun t => west (along r t) + u.centre (out r t)) := by
  have hv : ContDiff ℝ ∞ (along r) := by unfold along out;fun_prop
  have hc : ContDiff ℝ ∞ (fun t => u.centre (out r t)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    exact (u.centre_limit _ (hr.bounds.1.trans_le (hr.out_ge t)).ne').comp
      (f := out r) t (show ContDiff ℝ ∞ (out r) by unfold out;fun_prop).contDiffAt
  exact (((show ContDiff ℝ ∞ west by unfold west;fun_prop).comp hv).add hc)

theorem continuous : Continuous (route u A r) := by
  have hv : Continuous (along r) := by unfold along out;fun_prop
  unfold route acrossAt
  simp only [hr.max_out]
  exact (hr.central.continuous.add
    (hr.follows.comp (continuous_const.min (continuous_const.max hv)))).prodMk hv

theorem smooth (h : ∀ y, A y = 0) : ContDiff ℝ ∞ (route u A r) := by
  have hv : ContDiff ℝ ∞ (along r) := by unfold along out;fun_prop
  unfold route acrossAt
  simp only [hr.max_out,h,add_zero]
  exact hr.central.prodMk hv

theorem walks : Walk (fun t => (route u A r t).1) (along r) := by
  refine ⟨hr.continuous.fst.continuousOn,hr.continuous.snd.continuousOn,
    ?_,start r,?_,stop r,?_⟩
  · simp only [route,start,hr.left (by norm_num : (-1:ℝ) ≤ 0),west_mark]
  · simp only [route,stop,hr.right hr.bounds.2.le,← RowLaw.row,east_mark]
  intro t ht
  have hy := hr.bounds_along ht
  have hv : along r t ∈ strip := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  change (acrossAt u A r (along r t),along r t) ∈ strip ×ˢ strip
  refine ⟨?_,hv⟩
  rcases le_total (along r t) 0 with he|he
  · rw [hr.left he];exact west_in _
  rcases le_total (along r t) r with ha|ha
  · rw [hr.middle ⟨he,ha⟩];exact hr.within _
  rw [hr.right ha,← RowLaw.row]
  exact east_in _ _

theorem budget : Within (fun t => bank u (route u A r t)) 400 := by
  intro n τ hm ha hb
  let f := fun i => level (min (along r (τ i)) 0)
  have ht (i : ℕ) (hi : i ≤ n) : along r (τ i) ∈ times :=
    hr.bounds_along ⟨ha ▸ hm (Nat.zero_le i),hb ▸ hm hi⟩
  refine le_trans (b := ∑ i ∈ Finset.range n, (f i - f (i+1))) ?_ ?_
  · apply Finset.sum_le_sum
    intro i hi
    have he := Finset.mem_range.mp hi
    exact hr.paid (ht i he.le) (ht _ he) (hr.progress (hm (Nat.le_succ i)))
  rw [Finset.sum_range_sub']
  norm_num [f,ha,hb,start,stop]

theorem bill : feasible u.terrain 400 := by
  rw [RowLaw.terrain,move_bills,move_bills]
  exact ⟨_,_,hr.walks,hr.budget⟩

theorem chosen (h : ∀ y, A y = 0) : optimum u.terrain := by
  let W := wrap.thenMap across
  change optimum (bank u ∘ W.map)
  refine ⟨_,_,W.flip.walk hr.walks,?_,?_,W.backward.comp (hr.smooth h)⟩
  · intro t ht
    change 400 ≤ bank u (W.map (W.map.symm (route u A r t)))
    rw [Homeomorph.apply_symm_apply]
    exact hr.above (hr.bounds_along ht)
  change Within (fun t => bank u (W.map (W.map.symm (route u A r t)))) 400
  simpa only [Homeomorph.apply_symm_apply] using hr.budget

end Join
end Water.Ramble
