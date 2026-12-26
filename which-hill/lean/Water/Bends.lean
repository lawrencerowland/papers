import Water.Canyon

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Last
open Paired Paired.Sard

local notation "S" => Real.smoothTransition

variable {u v x y z : ℝ}

theorem in_square (hx : x ∈ strip) (hy : y ∈ strip) : (x,y) ∈ frame := by
  rw [← square_eq]
  exact ⟨hx,hy⟩

theorem near {p : Plane} (h : IsLocalMaxOn (raw u) frame p)
    (g : ℝ → Plane) (hg : ContinuousAt g 0) (h0 : g 0 = p)
    (hmem : ∀ t ∈ Ioo (0:ℝ) 1, g t ∈ frame) :
    ∃ t ∈ Ioo (0:ℝ) 1, raw u (g t) ≤ raw u p := by
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hl : Tendsto g (𝓝[>] (0:ℝ)) (𝓝[frame] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0 ▸ hg.continuousWithinAt,ht.mono hmem⟩
  exact (ht.and (hl.eventually (show ∀ᶠ q in 𝓝[frame] p, raw u q ≤ raw u p from h))).exists

theorem max_inner (hz : (x,y) ∈ frame) (hm : IsLocalMaxOn (raw u) frame (x,y)) :
    (x,y) ∈ Sard.inner := by
  by_contra hn
  have hmove {s t : ℝ} (hs : s ∈ strip) (ht : t ∈ Ioo (0:ℝ) 1) :
      (1-t)*s ∈ Ioo (-2:ℝ) 2 := by
    constructor <;> linarith [mul_le_mul_of_nonneg_left hs.1 (sub_nonneg.mpr ht.2.le),
      mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr ht.2.le),ht.1]
  have h : (x,y) ∈ strip ×ˢ strip := square_eq.symm ▸ hz
  obtain ⟨t,ht,hb⟩ := nearby hm (fun t => ((1-t)*x,(1-t)*y))
    (by fun_prop) (by simp) (fun _ hu => inner_sub ⟨hmove h.1 hu,hmove h.2 hu⟩)
  rw [rim u hz hn] at hb
  exact (pos u ⟨hmove h.1 ht,hmove h.2 ht⟩).not_ge hb

theorem middle_rises (hx : x ∈ strip) (hy : y ∈ Ioo (-1:ℝ) 0) :
    400 < level y * factor x y := by
  rw [level_b (Ioo_subset_Icc_self hy)]
  have ht := smoothTransition.pos_of_pos (neg_pos.mpr hy.2)
  have hb : factor x y ≥ 1-S (-y)*9/80 := by
    have he := cross_factor hx (west_bdd y)
    unfold factor
    linarith [mul_le_mul_of_nonneg_left (show (x-west y)^2 ≤ 9 by linarith) ht.le]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hb (by positivity))
  nlinarith [mul_le_of_le_one_left ht.le (smoothTransition.le_one (-y))]

theorem max_nonzero (hz : (x,y) ∈ frame) (hm : IsLocalMaxOn (raw u) frame (x,y)) :
    y ≠ 0 := by
  rintro rfl
  have hi := max_inner hz hm
  have hx : x ∈ strip := Ioo_subset_Icc_self hi.1
  obtain ⟨t,ht,hb⟩ := nearby hm (fun t => (x,-t))
    (by fun_prop) (by simp) (fun _ h => in_square hx ⟨by linarith [h.2],by linarith [h.1]⟩)
  rw [left_side _ _ (neg_nonpos.mpr ht.1.le),left_side _ _ le_rfl,
      pass_row,show factor x 0 = 1 by simp [factor],mul_one] at hb
  exact (mul_lt_mul_of_pos_left (middle_rises hx (by
    exact ⟨by linarith [ht.2],by linarith [ht.1]⟩ : -t ∈ Ioo (-1:ℝ) 0))
    (taper_pos hi.1)).not_ge hb

theorem max_west (hz : (x,y) ∈ frame) (hm : IsLocalMaxOn (raw u) frame (x,y))
    (hy : y < 0) : x = west y := by
  by_contra hn
  have hi := max_inner hz hm
  have hx : x ∈ strip := Ioo_subset_Icc_self hi.1
  have hs : y ∈ strip := Ioo_subset_Icc_self hi.2
  obtain ⟨t,ht,hb⟩ := nearby hm (fun t => ((1-t)*x+t*west y,y))
    (by fun_prop) (by simp) (fun _ h => in_square (blend_mem hx (west_in y) h) hs)
  let a := (1-t)*x+t*west y
  have ha : a ∈ strip := blend_mem hx (west_in y) ht
  have hv : (a-west y)^2 < (x-west y)^2 := by
    rw [show a-west y = (1-t)*(x-west y) by unfold a;ring,mul_pow]
    exact mul_lt_of_lt_one_left (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
      (by nlinarith [ht.1,ht.2])
  have h₁ : factor x y < factor a y := by
    unfold factor
    linarith [mul_lt_mul_of_pos_left hv (smoothTransition.pos_of_pos (neg_pos.mpr hy))]
  have hr : 0 < level y := by
    rw [level,extra_off hy.le,add_zero]
    exact foot_pos hi.2
  rw [left_side _ _ hy.le,left_side _ _ hy.le] at hb
  apply hb.not_gt
  exact (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h₁ hr) (taper_pos hi.1)).trans_le
    (mul_le_mul_of_nonneg_right (taper_towards x (west_bdd y) ht)
      (mul_nonneg hr.le (by linarith [factor_ge ha y])))


theorem max_east (hz : (x,y) ∈ frame) (hm : IsLocalMaxOn (raw u) frame (x,y))
    (hy : 0 < y) : x = east u y := by
  by_contra hn
  have hi := max_inner hz hm
  have hx : x ∈ strip := Ioo_subset_Icc_self hi.1
  have hs : y ∈ strip := Ioo_subset_Icc_self hi.2
  by_cases he : bump (x-east u y) = 0
  · have hbnd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : (1-t)*y ∈ Ioo (0:ℝ) y :=
      ⟨mul_pos (sub_pos.mpr ht.2) hy,by nlinarith [ht.1]⟩
    have hh (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : (1-t)*y ∈ strip :=
      ⟨by linarith [(hbnd t ht).1],(hbnd t ht).2.le.trans hs.2⟩
    obtain ⟨t,ht,hb⟩ := nearby hm (fun t => (x,(1-t)*y)) (by fun_prop)
      (by simp) (fun _ h => in_square hx (hh _ h))
    have hv := hbnd _ ht
    rw [right_side _ _ hv.1.le,right_side _ _ hy.le,he,mul_zero,add_zero] at hb
    apply hb.not_gt
    exact mul_lt_mul_of_pos_left ((down_base ⟨hv.1.le,(hh t ht).2⟩ ⟨hy.le,hs.2⟩ hv.2).trans_le
      (le_add_of_nonneg_right (mul_nonneg (extra_nonneg (hh t ht))
        (bump_bound _).1))) (taper_pos hi.1)
  obtain ⟨t,ht,hb⟩ := nearby hm (fun t => ((1-t)*x+t*east u y,y))
    (by fun_prop) (by simp) (fun _ h => in_square (blend_mem hx (east_in u y) h) hs)
  have hu := bump_up he hn ht
  have ha := (lt_of_le_of_lt (bump_bound _).1 hu).ne'
  rw [right_side _ _ hy.le,right_side _ _ hy.le,taper_at (east_bdd u y) ha,
    taper_at (east_bdd u y) he,one_mul,one_mul] at hb
  exact (add_lt_add_left (mul_lt_mul_of_pos_left hu (extra_pos ⟨hy,hi.2.2⟩)) _).not_ge hb


@[simp] theorem west_mark : west (-1) = -1 := by
  rw [west,smoothTransition.one_of_one_le (by norm_num)]
@[simp] theorem east_mark (u : ℝ) : east u 1 = 1 := by
  rw [east_fixed u (by norm_num),smoothTransition.one_of_one_le (by norm_num)]

@[simp] theorem left_top (u : ℝ) : raw u (-1,-1) = 800 := by
  simpa using west_top u (by norm_num : (-1:ℝ) ≤ 0)
@[simp] theorem right_top (u : ℝ) : raw u (1,1) = 800 := by
  simpa using east_top u (by norm_num : (0:ℝ) ≤ 1)

theorem peaks (hz : (x,y) ∈ frame) (hm : IsLocalMaxOn (raw u) frame (x,y)) :
    (x,y) = (-1,-1) ∨ (x,y) = (1,1) := by
  have hs : y ∈ strip := ⟨hz.1.2,hz.2.2⟩
  rcases (max_nonzero hz hm).lt_or_gt with hy|hy
  · left
    have he := max_west hz hm hy
    subst x
    have hh (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : (1-t)*y-t ∈ strip := by
      simpa [sub_eq_add_neg] using blend_mem hs (show (-1:ℝ) ∈ strip by norm_num [strip]) ht
    obtain ⟨t,ht,hb⟩ := nearby hm (fun t => (west ((1-t)*y-t),(1-t)*y-t))
      (by unfold west;fun_prop) (by simp) (fun _ h => in_square (west_in _) (hh _ h))
    rw [west_top _ (by nlinarith [ht.1,ht.2]),west_top _ hy.le] at hb
    rcases lt_trichotomy y (-1) with h|h|h
    · exact ((up_a ⟨hs.1,h.le⟩ ⟨(hh _ ht).1,by nlinarith [ht.2]⟩
        (by nlinarith [ht.1])).not_ge hb).elim
    · rw [h,west_mark]
    exact ((down_b ⟨by nlinarith [ht.2],by nlinarith [ht.1,ht.2]⟩ ⟨h.le,hy.le⟩
      (by nlinarith [ht.1])).not_ge hb).elim
  right
  have he := max_east hz hm hy
  subst x
  have hh (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : (1-t)*y+t ∈ strip := by
    simpa using blend_mem hs (show (1:ℝ) ∈ strip by norm_num [strip]) ht
  have hc : ContinuousAt (fun t => east u ((1-t)*y+t)) 0 := by
    have hu : ContinuousAt (east u) ((1-(0:ℝ))*y+0) := by simpa using east_cont u hy
    exact hu.comp (f := fun t => (1-t)*y+t) (by fun_prop)
  obtain ⟨t,ht,hb⟩ := near hm (fun t => (east u ((1-t)*y+t),(1-t)*y+t))
    (hc.prodMk (show ContinuousAt (fun t => (1-t)*y+t) 0 by fun_prop)) (by simp) (fun _ h => in_square (east_in _ _) (hh _ h))
  rw [east_top _ (by nlinarith [ht.1,ht.2]),east_top _ hy.le] at hb
  rcases lt_trichotomy y 1 with h|h|h
  · exact ((up_c ⟨hy.le,h.le⟩ ⟨by nlinarith [ht.1,ht.2],by nlinarith [ht.2]⟩
      (by nlinarith [ht.1])).not_ge hb).elim
  · rw [h,east_mark]
  exact ((down_d ⟨by nlinarith [ht.2],(hh _ ht).2⟩ ⟨h.le,hs.2⟩
    (by nlinarith [ht.1])).not_ge hb).elim

theorem valid (u : ℝ) : Admissible (raw u) := by
  refine ⟨smooth u,fun _ => rim u,fun _ => pos u,left_top u,right_top u,?_⟩
  rintro ⟨x,y⟩ hz
  refine ⟨peaks hz,fun h => ?_⟩
  have he : raw u (x,y) = 800 := h.elim (fun e => by rw [e,left_top]) (fun e => by rw [e,right_top])
  apply IsMaxOn.localize
  rintro ⟨v,w⟩ hw
  exact (below u v (show w ∈ strip from ⟨hw.1.2,hw.2.2⟩)).trans
    ((ceiling ⟨hw.1.2,hw.2.2⟩).trans_eq he.symm)

end Water.Last
