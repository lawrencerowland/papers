import Water.Closed

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Last
open Paired Paired.Sard

local notation "S" => Real.smoothTransition

open Wrap Spiral
variable {u v x y z : ℝ}

/-! The common twist changes neither the moving bump nor any
discrepancy on a chord. A radial spoke forms the common screen. -/

theorem small_bend (h : raw u (x,y) ≠ raw v (x,y)) :
    |x| ≤ 3/16 ∧ y ∈ Ioo (0:ℝ) (1/64) := by
  have ha : 0 < y := lt_of_not_ge fun he =>
    h ((left_side u x he).trans (left_side v x he).symm)
  have hb : y < 1/64 := by
    by_contra! he
    apply h
    rw [right_side _ _ ha.le,right_side _ _ ha.le,east_fixed u he,east_fixed v he]
  refine ⟨?_,ha,hb⟩
  by_contra! hn
  have hw (w : ℝ) : bump (x-east w y) = 0 := by
    by_contra hi
    linarith [bump_in hi,east_small w (show y ≤ 1/2 by linarith),abs_sub_abs_le_abs_sub x (east w y)]
  apply h
  rw [right_side _ _ ha.le,right_side _ _ ha.le,hw,hw]

theorem not_far {p : ℂ} (h : raw u (p.im,p.re) ≠ raw v (p.im,p.re)) : ‖p‖ < 1/4 := by
  obtain ⟨hx,ha,hb⟩ := small_bend h
  nlinarith [Hills.norm_formula p,sq_abs p.im,abs_nonneg p.im]

theorem limited {p : ℂ} (h : profile3D (hill u) p ≠ profile3D (hill v) p) :
    ‖p‖ < 1/4 ∧ raw u (p.im,p.re) ≠ raw v (p.im,p.re) := by
  rw [read_hill,read_hill] at h
  have hs := not_far h
  rw [turn_size] at hs
  rw [fixed (show ‖p‖ ≤ 69/200 by linarith)] at h
  exact ⟨hs,h⟩

theorem small_transfer (u : ℝ) {p : ℂ} (h : ‖p‖ < 1/4) :
    profile3D (hill u) p = raw u (p.im,p.re) := by
  rw [read_hill,fixed (show ‖p‖ ≤ 69/200 by linarith)]

theorem column_choice (u v x y : ℝ) :
    (hill u (x,y) = hill v (x,y) ∧ raw u (y,x) = raw v (y,x)) ∨
    (hill u (x,y) = raw u (y,x) ∧ hill v (x,y) = raw v (y,x)) := by
  let z : ℂ := ⟨x,y⟩
  have hf (w : ℝ) : hill w (x,y) = profile3D (hill w) z := by
    unfold profile3D;rw [xy,Complex.equivRealProdCLM_apply]
  rw [hf,hf]
  by_cases hs : ‖z‖ < 1/4
  · exact Or.inr ⟨small_transfer u hs,small_transfer v hs⟩
  exact Or.inl ⟨by_contra fun he => hs (limited (p := z) (u := u) (v := v) he).1,
    by_contra fun he => hs (not_far (p := z) (u := u) (v := v) he)⟩

theorem preserved (u v : ℝ) : Columns (hill u) (hill v) := by
  intro x _ E hE
  refine column_cancel
    (show Continuous (fun y => raw u (y,x)) from (smooth u).continuous.comp
      (continuous_id.prodMk continuous_const))
    (show Continuous (fun y => raw v (y,x)) from (smooth v).continuous.comp
      (continuous_id.prodMk continuous_const)) continuous_id ?_
    (row_law u v x) E hE
  exact fun y _ => column_choice u v x y

theorem unchanged (u v : ℝ) :
    Measure.map (hill u) ground = Measure.map (hill v) ground :=
  (preserved u v).law (outcome u).1.smooth.continuous (outcome v).1.smooth.continuous


theorem low_crest (hy : y ∈ Ioo (0:ℝ) (1/64)) : level y ≤ 600 := by
  have h := step_flip (1/2)
  rw [show (1:ℝ)-1/2=1/2 by norm_num] at h
  rw [level_c (show y ∈ Icc (0:ℝ) 1 from ⟨hy.1.le,by linarith [hy.2]⟩)]
  linarith [smoothTransition.monotone (by linarith [hy.2] : 4*y ≤ 1/2),
    smoothTransition.monotone (by linarith [hy.2] : y ≤ 1/2)]

theorem spoke (u : ℝ) (hr : y ∈ Ioo (69/200:ℝ) (7/20)) :
    raw u (0,y) = level y ∧ 700 ≤ level y := by
  have he : east u y = 0 := by
    rw [east_fixed _ (by linarith [hr.1] : 1/64 ≤ y),
      smoothTransition.zero_of_nonpos (by linarith [hr.2])]
  refine ⟨he ▸ east_top u (show 0 ≤ y by linarith [hr.1]),?_⟩
  rw [level_c (show y ∈ Icc (0:ℝ) 1 from ⟨by linarith [hr.1],by linarith [hr.2]⟩),
    smoothTransition.one_of_one_le (by linarith [hr.1] : 1 ≤ 4*y)]
  linarith [smoothTransition.nonneg y]

theorem inside_box {p : ℂ} (hp : ‖p‖ ≤ 2) : p ∈ box :=
  xy_box.mpr ⟨abs_le.mp ((Complex.abs_re_le_norm p).trans hp),
    abs_le.mp ((Complex.abs_im_le_norm p).trans hp)⟩

theorem half_way {p q : ℂ} {t : ℝ} (hp : ‖p‖ < 1/4) (hq : q ∉ box)
    (ht : t ∈ Ioo (0:ℝ) 1) (hu : ‖along p q t‖ < 7/20) : t ≤ 1/2 := by
  have hv : 2 < ‖q‖ := lt_of_not_ge fun h => hq (inside_box h)
  have hh := norm_sub_le (along p q t) p
  rw [along_dist _ _ ht.1.le] at hh
  have he := norm_sub_norm_le q p
  by_contra! hn
  nlinarith [show 7/4 < ‖q-p‖ by linarith]

theorem screened (u v : ℝ) :
    Shield box 800 1 (profile3D (hill u)) (profile3D (hill v)) := by
  refine ⟨zero_lt_one,?_⟩
  intro p _ he
  obtain ⟨hp,hg⟩ := limited he
  obtain ⟨hx,hy⟩ := small_bend hg
  have hl : p.re ∈ strip := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hm (w : ℝ) : profile3D (hill w) p ≤ 600 := by
    rw [small_transfer w hp]
    exact (below _ _ hl).trans (low_crest hy)
  apply (band 0).blocks (v := (1:ℂ)) (H₀ := 700)
    (by simp;linarith) norm_one _ zero_lt_one (max_le (hm u) (hm v))
  · intro q hq t ht hh
    simp only [band_c,hub,sub_zero,band_q] at hh
    linarith [half_way hp hq ht hh]
  · intro w hw hw'
    simp only [band_c,hub,sub_zero,band_p,band_q,zero_add,mul_one] at hw hw'
    rw [read_hill,read_hill,hw',Complex.ofReal_im,Complex.ofReal_re,
      (spoke u hw).1,(spoke v hw).1,band_q]
    exact ⟨rfl,(spoke u hw).2,by linarith [(spoke u hw).2]⟩
  intro w hw
  simp only [band_c,hub,sub_zero,band_q] at hw
  exact inside_box (by linarith)


theorem views (u v : ℝ) :
    SameImages box 800 1 (profile3D (hill u)) (profile3D (hill v)) := by
  have ht (w : ℝ) (z : ℂ) (hz : z ∈ box) : 0 ≤ profile3D (hill w) z := by
    by_cases hi : xy z ∈ Sard.inner
    · exact ((outcome w).1.pos _ hi).le
    exact ((outcome w).1.rim _ hz hi).ge
  exact (screened u v).images box_convex box_bound (ht u) (ht v)

def same (f g : Plane → ℝ) :=
  Measure.map f ground = Measure.map g ground ∧ Columns f g ∧
  SameImages box 800 1 (profile3D f) (profile3D g)

/-- Fixed records, fixed summits, fixed pass. The yes/no answer at
the critical waterline changes even under a jointly smooth motion. -/
theorem at_the_limit :
    (ContDiff ℝ ∞ (fun p : ℝ × Plane => hill p.1 p.2)) ∧
    (∀ u : ℝ, alternatives (hill u) u) ∧
    ∀ u v : ℝ, same (hill u) (hill v) :=
  ⟨family,outcome,fun u v => ⟨unchanged u v,preserved u v,views u v⟩⟩

end Water.Last
