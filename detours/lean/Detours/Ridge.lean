import Water.Force

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour


open Water.Last Real
namespace Ridge

/- We reuse the earlier hill one row at a time. The setting w may change
from row to row. Only the smoothness and centre hypotheses concern limits. -/

def base (w : ℝ → ℝ) (p : Plane) := raw (w p.2) p
def centre (w : ℝ → ℝ) (y : ℝ) := east (w y) y

structure Works (w : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (base w)
  cont : ∀ y > 0, ContinuousAt (centre w) y

variable {w : ℝ → ℝ} {x y : ℝ}

theorem frozen (hy : y < 0 ∨ 1/64 < y) :
    base w =ᶠ[𝓝[frame] (x,y)] raw 0 := by
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  have ho : IsOpen {p : Plane | p.2 < 0 ∨ 1/64 < p.2} :=
    (isOpen_lt continuous_snd continuous_const).union
      (isOpen_lt continuous_const continuous_snd)
  filter_upwards [ho.mem_nhds (x := (x,y)) hy] with p hp
  by_contra h
  have hz := (small_bend (x := p.1) (y := p.2) (u := w p.2) (v := 0) h).2
  rcases hp with h|h <;> linarith [hz.1,hz.2]

theorem inside (hz : (x,y) ∈ frame) (hm : IsLocalMaxOn (base w) frame (x,y)) :
    (x,y) ∈ Sard.inner := by
  by_contra hn
  have hmove {s t : ℝ} (hs : s ∈ strip) (ht : t ∈ Ioo (0:ℝ) 1) :
      (1-t)*s ∈ Ioo (-2:ℝ) 2 := by
    constructor <;> linarith [mul_le_mul_of_nonneg_left hs.1 (sub_nonneg.mpr ht.2.le),
      mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr ht.2.le),ht.1]
  have h : (x,y) ∈ strip ×ˢ strip := square_eq.symm ▸ hz
  obtain ⟨t,ht,hb⟩ := nearby hm (fun t => ((1-t)*x,(1-t)*y))
    (by fun_prop) (by simp) (fun _ hu => inner_sub ⟨hmove h.1 hu,hmove h.2 hu⟩)
  change raw _ ((1-t)*x,(1-t)*y) ≤ raw (w y) (x,y) at hb
  rw [rim (w y) hz hn] at hb
  exact (pos _ ⟨hmove h.1 ht,hmove h.2 ht⟩).not_ge hb

theorem off_bar (hz : (x,y) ∈ frame) (hm : IsLocalMaxOn (base w) frame (x,y)) :
    y ≠ 0 := by
  rintro rfl
  have hi := inside hz hm
  have hx : x ∈ strip := Ioo_subset_Icc_self hi.1
  obtain ⟨t,ht,hb⟩ := nearby hm (fun t => (x,-t))
    (by fun_prop) (by simp) (fun _ h => in_square hx ⟨by linarith [h.2],by linarith [h.1]⟩)
  unfold base at hb
  rw [left_side _ _ (neg_nonpos.mpr ht.1.le),left_side _ _ le_rfl,
      pass_row,show factor x 0 = 1 by simp [factor],mul_one] at hb
  exact (mul_lt_mul_of_pos_left (middle_rises hx (by
    exact ⟨by linarith [ht.2],by linarith [ht.1]⟩ : -t ∈ Ioo (-1:ℝ) 0))
    (taper_pos hi.1)).not_ge hb

theorem at_centre (hz : (x,y) ∈ frame) (hm : IsLocalMaxOn (base w) frame (x,y))
    (hy : 0 < y) : x = east (w y) y := by
  by_contra hn
  have hi := inside hz hm
  have hx : x ∈ strip := Ioo_subset_Icc_self hi.1
  have hs : y ∈ strip := Ioo_subset_Icc_self hi.2
  by_cases he : bump (x-east (w y) y) = 0
  · have hbnd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : (1-t)*y ∈ Ioo (0:ℝ) y :=
      ⟨mul_pos (sub_pos.mpr ht.2) hy,by nlinarith [ht.1]⟩
    have hh (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : (1-t)*y ∈ strip :=
      ⟨by linarith [(hbnd t ht).1],(hbnd t ht).2.le.trans hs.2⟩
    obtain ⟨t,ht,hb⟩ := nearby hm (fun t => (x,(1-t)*y)) (by fun_prop)
      (by simp) (fun _ h => in_square hx (hh _ h))
    have hv := hbnd _ ht
    unfold base at hb
    rw [right_side _ _ hv.1.le,right_side _ _ hy.le,he,mul_zero,add_zero] at hb
    apply hb.not_gt
    exact mul_lt_mul_of_pos_left ((down_base ⟨hv.1.le,(hh t ht).2⟩ ⟨hy.le,hs.2⟩ hv.2).trans_le
      (le_add_of_nonneg_right (mul_nonneg (extra_nonneg (hh t ht))
        (bump_bound _).1))) (taper_pos hi.1)
  obtain ⟨t,ht,hb⟩ := nearby hm (fun t => ((1-t)*x+t*east (w y) y,y))
    (by fun_prop) (by simp) (fun _ h => in_square (blend_mem hx (east_in (w y) y) h) hs)
  have hu := bump_up he hn ht
  have ha := (lt_of_le_of_lt (bump_bound _).1 hu).ne'
  change raw (w y) (_,y) ≤ raw (w y) (x,y) at hb
  rw [right_side _ _ hy.le,right_side _ _ hy.le,taper_at (east_bdd (w y) y) ha,
    taper_at (east_bdd (w y) y) he,one_mul,one_mul] at hb
  exact (add_lt_add_left (mul_lt_mul_of_pos_left hu (extra_pos ⟨hy,hi.2.2⟩)) _).not_ge hb



theorem summit (hw : Works w) (hz : (x,y) ∈ frame) (hm : IsLocalMaxOn (base w) frame (x,y)) :
    (x,y) = (-1,-1) ∨ (x,y) = (1,1) := by
  by_cases he : y < 0 ∨ 1/64 < y
  · exact peaks hz (hm.congr (frozen he) hz)
  push Not at he
  have hp : 0 < y := lt_of_le_of_ne he.1 (off_bar hz hm).symm
  have h : x = centre w y := at_centre hz hm hp
  subst x
  let g (z : ℝ) := (centre w z,z)
  have ht : Tendsto g (𝓝[>] y) (𝓝[frame] (centre w y,y)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨((hw.cont y hp).prodMk continuousAt_id).continuousWithinAt,?_⟩
    filter_upwards [Ioo_mem_nhdsGT (by linarith [he.2] : y < 1)] with z hz
    exact in_square (east_in _ _) ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hi : ∀ᶠ z in 𝓝[>] y, z ∈ Ioo y 1 := Ioo_mem_nhdsGT (by linarith [he.2])
  have hl : ∀ᶠ z in 𝓝[>] y, base w (g z) ≤ base w (centre w y,y) := ht.eventually hm
  obtain ⟨z,hz,hb⟩ := (hi.and hl).exists
  change raw (w z) (east (w z) z,z) ≤ raw (w y) (east (w y) y,y) at hb
  rw [east_top _ (hp.trans hz.1).le,east_top _ hp.le] at hb
  exact ((up_c ⟨hp.le,by linarith [he.2]⟩ ⟨(hp.trans hz.1).le,hz.2.le⟩ hz.1).not_ge hb).elim

theorem admissible (hw : Works w) : Admissible (base w) := by
  refine ⟨hw.smooth,fun p => rim (w p.2),fun p => pos (w p.2),left_top _,right_top _,?_⟩
  rintro ⟨x,y⟩ hz
  refine ⟨summit hw hz,fun h => ?_⟩
  have he : base w (x,y) = 800 := h.elim (fun e => by rw [e]; exact left_top _)
    (fun e => by rw [e]; exact right_top _)
  apply IsMaxOn.localize
  rintro ⟨v,z⟩ hv
  exact (below (w z) v (show z ∈ strip from ⟨hv.1.2,hv.2.2⟩)).trans
    ((ceiling ⟨hv.1.2,hv.2.2⟩).trans_eq he.symm)

end Ridge
end Detours
