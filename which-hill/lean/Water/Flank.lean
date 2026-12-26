import Water.Pulse

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water
open Paired Paired.Sard Last

/-! A common interface for the two oscillations. Every horizontal
slice is an old slice. Smoothness of the height field and regularity
of the centre off the joining line suffice for the same summit, pass,
histogram and exterior image conclusions. No limit for the centre
at the joining line is required. -/
structure RowLaw where
  setting : ℝ → ℝ
  centre : ℝ → ℝ
  row : ∀ y, east (setting y) y = centre y
  centre_limit : ∀ y : ℝ, y ≠ 0 → ContDiffAt ℝ ∞ centre y
  smooth : ContDiff ℝ ∞ (fun p : Plane => raw (setting p.2) p)

namespace RowLaw
variable {u v : RowLaw} {x y z : ℝ}

def bank (u : RowLaw) (p : Plane) := raw (u.setting p.2) p

theorem max_inner (hz : (x,y) ∈ frame) (hm : IsLocalMaxOn (bank u) frame (x,y)) :
    (x,y) ∈ Sard.inner := by
  by_contra hn
  have hmove {s t : ℝ} (hs : s ∈ strip) (ht : t ∈ Ioo (0:ℝ) 1) :
      (1-t)*s ∈ Ioo (-2:ℝ) 2 := by
    constructor <;> linarith [mul_le_mul_of_nonneg_left hs.1 (sub_nonneg.mpr ht.2.le),
      mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr ht.2.le),ht.1]
  have h : (x,y) ∈ strip ×ˢ strip := square_eq.symm ▸ hz
  obtain ⟨t,ht,hb⟩ := nearby hm (fun t => ((1-t)*x,(1-t)*y))
    (by fun_prop) (by simp) (fun _ hu => inner_sub ⟨hmove h.1 hu,hmove h.2 hu⟩)
  rw [bank,bank,rim _ hz hn] at hb
  exact (pos _ ⟨hmove h.1 ht,hmove h.2 ht⟩).not_ge hb

theorem max_nonzero (hz : (x,y) ∈ frame) (hm : IsLocalMaxOn (bank u) frame (x,y)) :
    y ≠ 0 := by
  rintro rfl
  have hi := max_inner hz hm
  have hx : x ∈ strip := Ioo_subset_Icc_self hi.1
  obtain ⟨t,ht,hb⟩ := nearby hm (fun t => (x,-t))
    (by fun_prop) (by simp) (fun _ h => in_square hx ⟨by linarith [h.2],by linarith [h.1]⟩)
  simp only [bank] at hb
  rw [left_side _ _ (neg_nonpos.mpr ht.1.le),left_side _ _ le_rfl,
      pass_row,show factor x 0 = 1 by simp [factor],mul_one] at hb
  exact (mul_lt_mul_of_pos_left (middle_rises hx (by
    exact ⟨by linarith [ht.2],by linarith [ht.1]⟩ : -t ∈ Ioo (-1:ℝ) 0))
    (taper_pos hi.1)).not_ge hb

/-! Local comparisons need no additional regularity of the centre at zero.
On a positive row translate the crest in the flat part of the taper. -/

theorem outside (u v : ℝ) (hx : 5/4 < |x|) : raw u (x,y) = raw v (x,y) := by
  have hn (w : ℝ) : bump (x-east w y) = 0 := by
    by_contra he
    have hh := abs_sub_abs_le_abs_sub x (east w y)
    linarith [bump_in he,east_bdd w y]
  rw [raw,raw,hn,hn]

theorem transfer (hi : (x,y) ∈ Sard.inner) (hm : IsLocalMaxOn (bank u) frame (x,y))
    (hy : 0 < y) (hx : |x| < 8/5) : IsLocalMax (raw (u.setting y)) (x,y) := by
  let a := u.setting y
  let g := fun p : Plane => (p.1-east a p.2+u.centre p.2,p.2)
  have he : g (x,y) = (x,y) := by simp [g,a,row]
  have hc : ContinuousAt g (x,y) := by
    have hs : ContinuousAt (Prod.snd : Plane → ℝ) (x,y) := continuousAt_snd
    have he' : ContinuousAt (fun p : Plane => east a p.2) (x,y) := (east_cont a hy).comp (g := east a) hs
    have hc' : ContinuousAt (fun p : Plane => u.centre p.2) (x,y) :=
      (centre_limit u y hy.ne').continuousAt.comp (g := u.centre) hs
    exact ((continuousAt_fst.sub he').add hc').prodMk hs
  have ht : Tendsto g (𝓝 (x,y)) (𝓝 (x,y)) := by simpa only [ContinuousAt,he] using hc
  have hn := hm.isLocalMax (mem_of_superset (inner_open.mem_nhds hi) inner_sub)
  have hh : ∀ᶠ p : Plane in 𝓝 (x,y), |p.1| < 8/5 :=
    (continuous_fst.abs.continuousAt).eventually (gt_mem_nhds hx)
  have hv : ∀ᶠ p : Plane in 𝓝 (x,y), 0 < p.2 :=
    continuous_snd.continuousAt.eventually (lt_mem_nhds hy)
  filter_upwards [hh,ht.eventually hh,hv,ht.eventually hn] with p h k hpos hle
  have heq : raw a p = bank u (g p) := by
    rw [bank,right_side _ _ hpos.le,right_side _ _ hpos.le,taper_full h.le,
      taper_full k.le,row]
    simp [g]
  exact heq.trans_le hle

theorem tops (hz : (x,y) ∈ frame) (hm : IsLocalMaxOn (bank u) frame (x,y)) :
    (x,y) = (-1,-1) ∨ (x,y) = (1,1) := by
  apply peaks (u := u.setting y) hz
  have hi := max_inner hz hm
  have hn := hm.isLocalMax (mem_of_superset (inner_open.mem_nhds hi) inner_sub)
  rcases (max_nonzero hz hm).lt_or_gt with h|h
  · apply IsLocalMax.on
    refine hn.congr ?_
    have he : ∀ᶠ p : Plane in 𝓝 (x,y), p.2 < 0 :=
      continuous_snd.continuousAt.eventually (gt_mem_nhds h)
    filter_upwards [he] with q hq
    rw [bank,left_side _ _ hq.le,left_side _ _ hq.le]
  by_cases hx : |x| < 8/5
  · exact (transfer hi hm h hx).on _
  apply IsLocalMax.on
  refine hn.congr ?_
  have he : ∀ᶠ p : Plane in 𝓝 (x,y), 5/4 < |p.1| :=
    continuous_fst.abs.continuousAt.eventually (lt_mem_nhds (show 5/4 < |x| by linarith))
  filter_upwards [he] with q hq
  exact outside _ _ hq

theorem valid (u : RowLaw) : Admissible (bank u) := by
  refine ⟨smooth u,?_,?_,left_top _,right_top _,?_⟩
  · rintro ⟨a,b⟩;exact rim _
  · rintro ⟨a,b⟩;exact pos _
  rintro ⟨a,b⟩ hz
  refine ⟨tops hz,fun h => ?_⟩
  have he : bank u (a,b) = 800 := by rcases h with h|h <;> rw [h,bank] <;> simp
  apply IsMaxOn.localize
  rintro ⟨v,w⟩ hw
  exact (below _ v (show w ∈ strip from ⟨hw.1.2,hw.2.2⟩)).trans
    ((ceiling ⟨hw.1.2,hw.2.2⟩).trans_eq he.symm)


end RowLaw
end Water
