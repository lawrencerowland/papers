import Grooves.Polar

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Climb
namespace Grooves

variable {x y u s t : ℝ} (B : Pulse)

theorem rim {p : Plane} (hp : p ∈ frame) (he : p ∉ Sard.inner) : hill B p = 0 := by
  obtain ⟨x,y⟩ := p
  rw [← square_eq] at hp
  change (x ∈ strip ∧ y ∈ strip) at hp
  by_cases h : x = -2 ∨ x = 2
  · simp only [hill,edge_zero h,zero_mul]
  have hx : x ∈ Ioo (-2:ℝ) 2 := ⟨lt_of_le_of_ne hp.1.1 (Ne.symm (not_or.mp h).1),
    lt_of_le_of_ne hp.1.2 (not_or.mp h).2⟩
  by_cases k : y = -2 ∨ y = 2
  · simp only [hill,edge_zero k,mul_zero,zero_mul]
  exact (he ⟨hx,lt_of_le_of_ne hp.2.1 (Ne.symm (not_or.mp k).1),
    lt_of_le_of_ne hp.2.2 (not_or.mp k).2⟩).elim

theorem crown_range (hx : x ∈ strip) : 392 ≤ crown x ∧ crown x ≤ 800 := by
  have h : (x^2-1)^2 ≤ 9 := by
    have h1 : x^2 ≤ 4 := by nlinarith [hx.1,hx.2]
    nlinarith [sq_nonneg x]
  have hc : centre x ^ 2 ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (centre_bound x)
    nlinarith
  unfold crown
  constructor <;> nlinarith [sq_nonneg (centre x),sq_nonneg (x^2-1)]

theorem plain_pos (hx : x ∈ strip) (hy : y ∈ strip) : 12 < plain x y := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (centre_bound x)
  have h : (y-centre x)^2 ≤ 9 := by nlinarith [hy.1,hy.2]
  unfold plain off
  linarith [(crown_range hx).1]

theorem pos {p : Plane} (hp : p ∈ Sard.inner) : 0 < hill B p := by
  apply mul_pos (mul_pos (edge_pos hp.1) (edge_pos hp.2))
  have hl := loss_bounds B p.1 p.2
  have h := plain_pos (Ioo_subset_Icc_self hp.1) (Ioo_subset_Icc_self hp.2)
  unfold groundModel
  linarith [hl.2,(B.bounds (rad p.1 p.2)).2]

theorem ceiling {p : Plane} (hp : p ∈ frame) : hill B p ≤ 800 := by
  rw [← square_eq] at hp
  have hh : groundModel B p.1 p.2 ≤ 800 := by
    unfold groundModel plain
    linarith [(loss_bounds B p.1 p.2).1,(crown_range hp.1).2,sq_nonneg (off p.1 p.2)]
  exact (mul_le_mul_of_nonneg_left hh
    (mul_nonneg (Climb.Ring.edge_nn _) (Climb.Ring.edge_nn _))).trans
    (mul_le_of_le_one_left (by norm_num)
      (mul_le_one₀ (edge_le _) (Climb.Ring.edge_nn _) (edge_le _)))

theorem left : hill B (-1,-1) = 800 := by
  rw [uncut B (by norm_num) (by norm_num),
    loss_axis _ (Or.inl rfl) (by rw [off,centre_left (by norm_num)]; norm_num)]
  norm_num [plain,off,crown,centre_left (show (-1:ℝ) ≤ -1/2 by norm_num)]

theorem right : hill B (1,1) = 800 := by
  rw [uncut B (by norm_num) (by norm_num),
    loss_axis _ (Or.inr rfl) (by rw [off,centre_right (by norm_num)]; norm_num)]
  norm_num [plain,off,crown,centre_right (show (1:ℝ)/2 ≤ 1 by norm_num)]

theorem interior (hz : (x,y) ∈ frame) (hm : IsLocalMaxOn (hill B) frame (x,y)) :
    (x,y) ∈ Sard.inner := by
  by_contra hn
  have hmove {s t : ℝ} (hs : s ∈ strip) (ht : t ∈ Ioo (0:ℝ) 1) :
      (1-t)*s ∈ Ioo (-2:ℝ) 2 := by
    constructor <;> linarith [mul_le_mul_of_nonneg_left hs.1 (sub_nonneg.mpr ht.2.le),
      mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr ht.2.le),ht.1]
  have h : (x,y) ∈ strip ×ˢ strip := square_eq.symm ▸ hz
  obtain ⟨t,ht,hb⟩ := nearby hm (fun t => ((1-t)*x,(1-t)*y))
    (by fun_prop) (by simp) (fun _ hu => inner_sub ⟨hmove h.1 hu,hmove h.2 hu⟩)
  rw [rim B hz hn] at hb
  exact (pos B ⟨hmove h.1 ht,hmove h.2 ht⟩).not_ge hb


def back (p : Plane) := edge p.1 * edge p.2 * plain p.1 p.2

theorem ridge_form (x : ℝ) : back (x,centre x) = edge x * crown x := by
  simp [back,plain,off,edge_one ((centre_bound x).trans (by norm_num : (1:ℝ) ≤ 1.6))]

theorem on_ridge (hi : (x,y) ∈ Sard.inner) (hm : IsLocalMaxOn back frame (x,y)) :
    y = centre x := by
  by_contra hn
  have hx : x ∈ strip := Ioo_subset_Icc_self hi.1
  have hy : y ∈ strip := Ioo_subset_Icc_self hi.2
  have hc : centre x ∈ strip := by
    obtain ⟨ha,hb⟩ := abs_le.mp (centre_bound x)
    exact ⟨by linarith,by linarith⟩
  obtain ⟨t,ht,hb⟩ := nearby hm (fun t => (x,(1-t)*y+t*centre x))
    (by fun_prop) (by simp) (fun _ h => on_frame hx (blend_mem hy hc h))
  have hq : ((1-t)*y+t*centre x-centre x)^2 < (y-centre x)^2 := by
    rw [show (1-t)*y+t*centre x-centre x = (1-t)*(y-centre x) by ring,mul_pow]
    exact mul_lt_of_lt_one_left (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
      (by nlinarith [ht.1,ht.2])
  have hh : plain x y < plain x ((1-t)*y+t*centre x) := by unfold plain off;linarith
  have he := mul_le_mul_of_nonneg_left (edge_toward y (centre_bound x) ht) (edge_pos hi.1).le
  exact hb.not_gt ((mul_lt_mul_of_pos_left hh (mul_pos (edge_pos hi.1) (edge_pos hi.2))).trans_le
    (mul_le_mul_of_nonneg_right he (by linarith [plain_pos hx hy])))

def ridge (x : ℝ) := edge x * crown x

theorem ridge_even (x : ℝ) : ridge (-x) = ridge x := by
  rw [ridge,ridge,Climb.Ring.edge_even]
  unfold crown
  rw [centre_odd]
  ring

theorem rise : StrictMonoOn ridge (Icc (0:ℝ) 1) := by
  intro a ha b hb hab
  have h : 0 ≤ centre a := centre_zero ▸ centre_mono ha.1
  have hc := centre_mono hab.le
  have hu : a^2 < b^2 := by nlinarith [ha.1]
  have hk : b^2 ≤ 1 := by nlinarith [hb.1,hb.2]
  have hh : (b^2-1)^2 < (a^2-1)^2 := by nlinarith
  rw [ridge,ridge,edge_one (abs_le.mpr ⟨by linarith [ha.1],by linarith [ha.2]⟩),
    edge_one (abs_le.mpr ⟨by linarith [hb.1],by linarith [hb.2]⟩)]
  unfold crown
  nlinarith

theorem fall : StrictAntiOn ridge (Icc (1:ℝ) 2) := by
  intro a ha b hb hab
  have hu : a^2 < b^2 := by nlinarith [ha.1]
  have hk : 1 ≤ a^2 := by nlinarith [ha.1]
  have hh : (a^2-1)^2 < (b^2-1)^2 := by nlinarith
  have ha' : a ∈ Ioo (-2:ℝ) 2 := ⟨by linarith [ha.1],by linarith [hb.2]⟩
  have hf : crown b < crown a := by
    rw [crown,crown,centre_right (show 1/2 ≤ b by linarith [hb.1]),
      centre_right (show 1/2 ≤ a by linarith [ha.1])]
    linarith
  have he : edge b ≤ edge a := Climb.Ring.edge_anti (by
    rw [abs_of_pos (show 0 < b by linarith [hb.1]),abs_of_pos (show 0 < a by linarith [ha.1])]
    exact hab.le)
  exact (mul_le_mul_of_nonneg_right he (show 0 ≤ crown b by
    linarith [(crown_range (x:=b) ⟨by linarith [hb.1],hb.2⟩).1])).trans_lt
      (mul_lt_mul_of_pos_left hf (edge_pos ha'))

theorem axis_peak (hx : x ∈ Ioo (-2:ℝ) 2) (hm : IsLocalMax ridge x) : |x| = 1 := by
  have h : IsLocalMax ridge |x| := by
    rcases le_total 0 x with h|h
    · rwa [abs_of_nonneg h]
    rw [abs_of_nonpos h]
    have hu : Tendsto Neg.neg (𝓝 (-x)) (𝓝 x) := by
      have hn : Tendsto (fun y : ℝ => -y) (𝓝 (-x)) (𝓝 (- -x)) := continuous_neg.continuousAt
      rw [neg_neg] at hn
      exact hn
    filter_upwards [hu.eventually hm] with s hs
    rwa [ridge_even] at hs ⊢
  rcases lt_trichotomy |x| 1 with h'|h'|h'
  · exact (no_up h rise (abs_nonneg x) h').elim
  · exact h'
  exact (no_down h fall h' (abs_le.mpr ⟨hx.1.le,hx.2.le⟩)).elim

theorem peak_only (hz : (x,y) ∈ frame) (hm : IsLocalMaxOn (hill B) frame (x,y)) :
    (x,y) = ((-1:ℝ),(-1:ℝ)) ∨ (x,y) = ((1:ℝ),(1:ℝ)) := by
  have hi := interior B hz hm
  have h : ∀ᶠ p in 𝓝[frame] (x,y), hill B p ≤ hill B (x,y) := hm
  rw [nhdsWithin_eq_nhds.mpr (mem_of_superset (inner_open.mem_nhds hi) inner_sub)] at h
  by_cases hr : rad x y < 1/16
  · have hq : rad x y = 0 := le_antisymm (le_of_not_gt (fun hp => cap_no_max hp hr h)) (rad_nn x y)
    have hu : x^2-1 = 0 := by nlinarith [rad_u (x:=x) (y:=y)]
    have hv : off x y = 0 := by nlinarith [rad_v (x:=x) (y:=y)]
    have hy := sub_eq_zero.mp hv
    rcases eq_or_eq_neg_of_sq_eq_sq x 1 (by linarith) with hx|hx
    · right
      exact Prod.ext hx (hy.trans (centre_right (by linarith)))
    left
    exact Prod.ext hx (hy.trans (centre_left (by linarith)))
  have eh : ∀ᶠ p : Plane in 𝓝 (x,y), hill B p = back p := by
    have hl : ∀ᶠ p : Plane in 𝓝 (x,y), 1/32 < rad p.1 p.2 :=
      radius_smooth.continuous.continuousAt.eventually
        (lt_mem_nhds (show 1/32 < rad x y by linarith))
    filter_upwards [hl] with p hp
    rw [hill,groundModel,loss_zero B hp.le,sub_zero,back]
  have hb : IsLocalMax back (x,y) := by
    have eq := eh.self_of_nhds
    filter_upwards [h,eh] with p ht he
    rwa [← he,← eq]
  have hy := on_ridge hi (show IsLocalMaxOn back frame (x,y) from
    (show ∀ᶠ p in 𝓝 (x,y), back p ≤ back (x,y) from hb).filter_mono nhdsWithin_le_nhds)
  subst y
  have hm' : IsLocalMax ridge x := by
    have ht : Tendsto (fun t : ℝ => (t,centre t)) (𝓝 x) (𝓝 (x,centre x)) :=
      (continuous_id.prodMk centre_smooth.continuous).continuousAt
    filter_upwards [ht.eventually hb] with v hv
    rwa [ridge_form,ridge_form] at hv
  have he := axis_peak hi.1 hm'
  rcases le_total x 0 with h'|h'
  · left
    rw [abs_of_nonpos h'] at he
    exact Prod.ext (by linarith) (centre_left (by linarith))
  right
  rw [abs_of_nonneg h'] at he
  exact Prod.ext he (centre_right (by linarith))

theorem admissible : Admissible (hill B) where
  smooth := smooth B
  rim _ hp he := rim B hp he
  pos _ hp := pos B hp
  left := left B
  right := right B
  maxima := by
    rintro ⟨x,y⟩ hp
    refine ⟨peak_only B hp,?_⟩
    intro he
    have hh : hill B (x,y) = 800 := by
      rcases he with he|he
      · rw [he,left]
      rw [he,right]
    apply IsMaxOn.localize
    intro p h
    exact (ceiling B h).trans_eq hh.symm

end Grooves
