import Paired.Climb
/-! Geometry common to the new hills and the third example.
q allows the uncorrected far peak of §9 to sit at depth 1/2. -/
noncomputable section
open Set Filter Topology Metric Real TwoSummits
open scoped ContDiff
namespace Paired
open Sard

structure Crest where
  R : ℝ → ℝ
  p : ℝ → ℝ
  k : ℝ
  b : ℝ
  q : ℝ
  smoothR : ContDiff ℝ ∞ R
  smoothP : ContDiff ℝ ∞ p
  curvature : k ∈ Ioc (0:ℝ) (1/80)
  centre : b ∈ Ioo (-1:ℝ) q
  rear : q < 2
  near0 : R (-2) = 0
  far0 : R 2 = 0
  near800 : R (-1) = 800
  far800 : R q = 800
  p0 : p (-1) = -1
  p1 : p q = 1
  rangeP : ∀ y ∈ strip, |p y| ≤ 1
  base : 0 < R b
  rise₁ : StrictMonoOn R (Icc (-2) (-1))
  fall₁ : StrictAntiOn R (Icc (-1) b)
  rise₂ : StrictMonoOn R (Icc b q)
  fall₂ : StrictAntiOn R (Icc q 2)

def filled (k p h x : ℝ) := taper x * (h * (1-k*(x-p)^2))

namespace Crest
variable (A : Crest)

def hill (z : Plane) := filled A.k (A.p z.2) (A.R z.2) z.1

theorem smooth : ContDiff ℝ ∞ A.hill := by
  have h := A.smoothR
  have hh := A.smoothP
  unfold hill filled
  fun_prop

variable {x y z t : ℝ}

theorem b_in : A.b ∈ strip :=
  ⟨by linarith [A.centre.1],A.centre.2.le.trans A.rear.le⟩

theorem q_in : A.q ∈ strip := ⟨by linarith [A.centre.1,A.centre.2],A.rear.le⟩

theorem p_in (hy : y ∈ strip) : A.p y ∈ strip := by
  have h := abs_le.mp (A.rangeP y hy)
  exact ⟨by linarith,by linarith⟩

theorem above (hy : y ∈ Icc (-1) A.q) : A.R A.b ≤ A.R y := by
  rcases le_total y A.b with hh|hh
  · exact A.fall₁.antitoneOn ⟨hy.1,hh⟩ (right_mem_Icc.mpr A.centre.1.le) hh
  exact A.rise₂.monotoneOn (left_mem_Icc.mpr A.centre.2.le) ⟨hh,hy.2⟩ hh

theorem positive (hy : y ∈ Ioo (-2:ℝ) 2) : 0 < A.R y := by
  rcases le_total y (-1) with h|h
  · rw [← A.near0]
    exact A.rise₁ (by norm_num) ⟨hy.1.le,h⟩ hy.1
  rcases le_total A.q y with h'|h'
  · rw [← A.far0]
    exact A.fall₂ ⟨h',hy.2.le⟩ (right_mem_Icc.mpr A.rear.le) hy.2
  exact A.base.trans_le (A.above ⟨h,h'⟩)

theorem nonneg (hy : y ∈ strip) : 0 ≤ A.R y := by
  rcases hy.1.eq_or_lt with h|h
  · rw [← h,A.near0]
  rcases hy.2.eq_or_lt with h'|h'
  · rw [h',A.far0]
  exact (A.positive ⟨h,h'⟩).le

theorem ceiling (hy : y ∈ strip) : A.R y ≤ 800 := by
  rcases le_total y (-1) with h|h
  · exact (A.rise₁.monotoneOn ⟨hy.1,h⟩ (by norm_num) h).trans_eq A.near800
  rcases le_total y A.b with i|i
  · exact (A.fall₁.antitoneOn (left_mem_Icc.mpr A.centre.1.le) ⟨h,i⟩ h).trans_eq A.near800
  rcases le_total y A.q with j|j
  · exact (A.rise₂.monotoneOn ⟨i,j⟩ (right_mem_Icc.mpr A.centre.2.le) j).trans_eq A.far800
  exact (A.fall₂.antitoneOn (left_mem_Icc.mpr A.rear.le) ⟨j,hy.2⟩ j).trans_eq A.far800

theorem factor (hx : x ∈ strip) (hy : y ∈ strip) :
    71/80 ≤ 1-A.k*(x-A.p y)^2 := by
  linarith [cross_factor hx (A.rangeP y hy),
    mul_le_mul_of_nonneg_right A.curvature.2 (sq_nonneg (x-A.p y))]

theorem on_crest (hy : y ∈ strip) : A.hill (A.p y,y) = A.R y := by
  simp [hill,filled,taper_full (x := A.p y) (by linarith [A.rangeP y hy])]

theorem below (hx : x ∈ strip) (hy : y ∈ strip) : A.hill (x,y) ≤ A.R y := by
  have hp := A.nonneg hy
  have hq : 0 ≤ 1-A.k*(x-A.p y)^2 := by linarith [A.factor hx hy]
  exact (mul_le_of_le_one_left (mul_nonneg hp hq) (smoothTransition.le_one _)).trans
    (mul_le_of_le_one_right hp (sub_le_self _ (mul_nonneg A.curvature.1.le (sq_nonneg _))))

theorem left : A.hill (-1,-1) = 800 := by
  simpa [A.p0,A.near800] using A.on_crest (y := -1) (by norm_num [strip])

theorem right : A.hill (1,A.q) = 800 := by
  simpa [A.p1,A.far800] using A.on_crest A.q_in

theorem edge (hz : (x,y) ∈ frame) (he : (x,y) ∉ Sard.inner) : A.hill (x,y) = 0 := by
  have hw {t : ℝ} (ht : t^2=4) : taper t = 0 :=
    smoothTransition.zero_of_nonpos (by rw [ht];norm_num)
  rw [← square_eq] at hz
  rcases hz.1.1.eq_or_lt with h|h
  · change -2 = x at h; subst x; simp [hill,filled,hw (t := -2) (by norm_num)]
  rcases hz.1.2.eq_or_lt with h'|h'
  · change x = 2 at h'; subst x; simp [hill,filled,hw (t := 2) (by norm_num)]
  rcases hz.2.1.eq_or_lt with i|i
  · change -2 = y at i; subst y; simp [hill,filled,A.near0]
  rcases hz.2.2.eq_or_lt with i'|i'
  · change y = 2 at i'; subst y; simp [hill,filled,A.far0]
  exact (he ⟨⟨h,h'⟩,i,i'⟩).elim

theorem interior (hz : (x,y) ∈ Sard.inner) : 0 < A.hill (x,y) := by
  have hp : 0 < taper x := smoothTransition.pos_of_pos (by
    have hx : x ∈ Ioo (-2:ℝ) 2 := hz.1
    nlinarith [hx.1,hx.2])
  have hh := A.factor (x := x) (y := y) (Ioo_subset_Icc_self hz.1) (Ioo_subset_Icc_self hz.2)
  exact mul_pos hp (mul_pos (A.positive hz.2) (by linarith))

theorem critical_spine (hz : (x,y) ∈ Sard.inner) (hg : fderiv ℝ A.hill (x,y) = 0) :
    x = A.p y := by
  by_contra hn
  have hx : x ∈ strip := Ioo_subset_Icc_self hz.1
  have hy : y ∈ strip := Ioo_subset_Icc_self hz.2
  let v := A.p y
  let w := fun t : ℝ => ((1-t)*x+t*v,y)
  have hw : DifferentiableAt ℝ w 0 := by unfold w;fun_prop
  have ht : HasDerivAt (A.hill ∘ w) 0 0 := by
    have hh := ((A.smooth.differentiable (by simp)) (w 0)).hasFDerivAt.comp_hasDerivAt
      0 hw.hasDerivAt
    rw [show w 0 = (x,y) by simp [w],hg,ContinuousLinearMap.zero_apply] at hh
    exact hh
  have ha := A.positive (y := y) hz.2
  have hk := A.curvature.1
  have hp : 0 < taper x := smoothTransition.pos_of_pos (by
    have hx' : x ∈ Ioo (-2:ℝ) 2 := hz.1
    nlinarith [hx'.1,hx'.2])
  let B := taper x * A.R y * A.k * (x-v)^2
  have hb : 0 < B := mul_pos (mul_pos (mul_pos hp ha) hk) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
  obtain ⟨t,ht',hlo⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).and
    (ht.tendsto_slope_zero_right.eventually (gt_mem_nhds hb))).exists
  rw [zero_add,smul_eq_mul,inv_mul_lt_iff₀ ht'.1,sub_lt_iff_lt_add] at hlo
  apply hlo.not_ge
  let z := (1-t)*x+t*v
  have hq : 0 ≤ 1-A.k*(z-v)^2 := by
    have hr : 71/80 ≤ 1-A.k*(z-v)^2 := A.factor (blend_mem hx (A.p_in hy) ht') hy
    linarith
  have hi := mul_le_mul_of_nonneg_right (taper_towards x (A.rangeP y hy) ht')
    (mul_nonneg ha.le hq)
  have h₁ : t*B + taper x*(A.R y*(1-A.k*(x-v)^2)) ≤ taper x*(A.R y*(1-A.k*(z-v)^2)) := by
    have hl := mul_nonneg (show 0 ≤ t*(1-t) by nlinarith [ht'.1,ht'.2]) hb.le
    unfold B z at *
    linarith
  simp only [Function.comp_apply,w,zero_mul,sub_zero,one_mul,add_zero,hill,filled]
  exact h₁.trans hi

theorem critical_row (hz : (x,y) ∈ Sard.inner) (hg : fderiv ℝ A.hill (x,y) = 0) :
    A.hill (x,y) = A.R y ∧ deriv A.R y = 0 := by
  have he := A.critical_spine hz hg
  subst x
  let w := fun t => (A.p t,t)
  have hw := (A.smoothP.differentiable (by simp) y).prodMk (differentiableAt_id (𝕜 := ℝ))
  have hh := ((A.smooth.differentiable (by simp)) (w y)).hasFDerivAt.comp_hasDerivAt
    y hw.hasDerivAt
  rw [show w y = (A.p y,y) from rfl,hg,ContinuousLinearMap.zero_apply] at hh
  refine ⟨A.on_crest (Ioo_subset_Icc_self hz.2),HasDerivAt.deriv (hh.congr_of_eventuallyEq ?_)⟩
  filter_upwards [isOpen_Ioo.mem_nhds (show y ∈ Ioo (-2:ℝ) 2 from hz.2)] with t ht
  exact (A.on_crest (Ioo_subset_Icc_self ht)).symm

theorem peaks (hz : (x,y) ∈ frame) :
    IsLocalMaxOn A.hill frame (x,y) ↔ (x,y) = (-1,-1) ∨ (x,y) = (1,A.q) := by
  have hx : x ∈ strip := ⟨hz.1.1,hz.2.1⟩
  have hy : y ∈ strip := ⟨hz.1.2,hz.2.2⟩
  constructor
  · intro hm
    have hmove {u t : ℝ} (hu : u ∈ strip) (ht : t ∈ Ioo (0:ℝ) 1) :
        (1-t)*u ∈ Ioo (-2:ℝ) 2 := by
      constructor <;> linarith [mul_le_mul_of_nonneg_left hu.1 (sub_nonneg.mpr ht.2.le),
        mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.mpr ht.2.le),ht.1]
    have hi : (x,y) ∈ Sard.inner := by
      by_contra hn
      obtain ⟨t,ht,hb⟩ := nearby hm (fun t => ((1-t)*x,(1-t)*y))
        (by fun_prop) (by simp) (fun _ hu => inner_sub ⟨hmove hx hu,hmove hy hu⟩)
      rw [A.edge hz hn] at hb
      exact (A.interior ⟨hmove hx ht,hmove hy ht⟩).not_ge hb
    have hsp := A.critical_spine hi (hm.isLocalMax
      (mem_of_superset (inner_open.mem_nhds hi) inner_sub)).fderiv_eq_zero
    subst x
    have go (z : ℝ) (hz : z ∈ strip) :
        ∃ t ∈ Ioo (0:ℝ) 1, A.R ((1-t)*y+t*z) ≤ A.R y := by
      have hh := A.smoothP.continuous
      obtain ⟨t,ht,hle⟩ := nearby hm (fun t => (A.p ((1-t)*y+t*z),(1-t)*y+t*z))
        (by fun_prop) (by simp) (fun _ hu => by
          rw [← square_eq]
          exact ⟨A.p_in (blend_mem hy hz hu),blend_mem hy hz hu⟩)
      rw [A.on_crest (blend_mem hy hz ht),A.on_crest hy] at hle
      exact ⟨t,ht,hle⟩
    rcases le_total y A.b with h|h
    · left
      obtain ⟨t,ht,hle⟩ := go (-1) (by norm_num [strip])
      have ha := blend_mem hy (show (-1:ℝ) ∈ strip by norm_num [strip]) ht
      rcases lt_trichotomy y (-1) with hs|hs|hs
      · exact ((A.rise₁ ⟨hy.1,hs.le⟩ ⟨ha.1,by nlinarith [ht.2]⟩
          (by nlinarith [ht.1])).not_ge hle).elim
      · rw [hs,A.p0]
      exact ((A.fall₁ ⟨by nlinarith [ht.2],by nlinarith [ht.1]⟩ ⟨hs.le,h⟩
        (by nlinarith [ht.1])).not_ge hle).elim
    right
    obtain ⟨t,ht,hle⟩ := go A.q A.q_in
    have ha := blend_mem hy A.q_in ht
    rcases lt_trichotomy y A.q with hs|hs|hs
    · exact ((A.rise₂ ⟨h,hs.le⟩ ⟨by nlinarith [ht.1],by nlinarith [ht.2]⟩
        (by nlinarith [ht.1])).not_ge hle).elim
    · rw [hs,A.p1]
    exact ((A.fall₂ ⟨by nlinarith [ht.2],ha.2⟩ ⟨hs.le,hy.2⟩
      (by nlinarith [ht.1])).not_ge hle).elim
  intro hh
  have ht : A.hill (x,y) = 800 := by rcases hh with e|e <;> rw [e];exact A.left;exact A.right
  apply IsMaxOn.localize
  intro z hz
  rw [ht]
  rw [← square_eq] at hz
  exact (A.below hz.1 hz.2).trans (A.ceiling hz.2)

/-- A continuous change of coordinates can relocate the far summit.
Ordinary area is handled by a separate argument. -/
structure Placement where
  forward : Plane → Plane
  back : Plane → Plane
  fc : Continuous forward
  bc : Continuous back
  inv : ∀ z ∈ frame, back (forward z) = z
  inv' : ∀ z ∈ frame, forward (back z) = z
  into : MapsTo forward frame frame
  onto : MapsTo back frame frame
  core : ∀ z ∈ frame, back z ∈ Sard.inner ↔ z ∈ Sard.inner
  near : forward (-1,-1) = (-1,-1)
  far : forward (1,A.q) = (1,1)
  regular : ContDiff ℝ ∞ (A.hill ∘ back)

def placed (W : A.Placement) := A.hill ∘ W.back

def fixed (hq : A.q = 1) : A.Placement where
  forward := id
  back := id
  fc := continuous_id
  bc := continuous_id
  inv := fun _ _ => rfl
  inv' := fun _ _ => rfl
  into := fun _ hx => hx
  onto := fun _ hx => hx
  core := fun _ _ => Iff.rfl
  near := rfl
  far := by simp [hq]
  regular := A.smooth

theorem placed_eq (W : A.Placement) {z : Plane} (hz : z ∈ frame) :
    A.placed W (W.forward z) = A.hill z := by
  rw [placed,Function.comp_apply,W.inv _ hz]

theorem admissible (W : A.Placement) : Admissible (A.placed W) := by
  have hl : A.placed W (-1,-1) = 800 := by
    rw [← W.near,A.placed_eq W (by norm_num [frame,Prod.le_def]),A.left]
  have hr : A.placed W (1,1) = 800 := by
    rw [← W.far,A.placed_eq W (by rw [← square_eq];exact ⟨by norm_num [strip],A.q_in⟩),A.right]
  refine ⟨W.regular,fun z hz hn => A.edge (W.onto hz) (mt (W.core z hz).mp hn),
    fun z hz => A.interior ((W.core _ (inner_sub hz)).mpr hz),hl,hr,?_⟩
  intro z hz
  constructor
  · intro hm
    have hh : IsLocalMaxOn A.hill frame (W.back z) := by
      have ht : Tendsto W.forward (𝓝[frame] (W.back z)) (𝓝[frame] z) := by
        have ha := W.fc.continuousWithinAt (s := frame) (x := W.back z) |>.tendsto_nhdsWithin W.into
        rwa [W.inv' z hz] at ha
      change ∀ᶠ x in 𝓝[frame] z, A.placed W x ≤ A.placed W z at hm
      change ∀ᶠ x in 𝓝[frame] (W.back z), A.hill x ≤ A.hill (W.back z)
      filter_upwards [ht.eventually hm,self_mem_nhdsWithin] with x hx hx'
      rw [A.placed_eq W hx'] at hx
      exact hx
    rcases (A.peaks (W.onto hz)).mp hh with h|h
    · left; change W.back z = (-1,-1) at h; rw [← W.inv' z hz,h,W.near]
    right; change W.back z = (1,A.q) at h; rw [← W.inv' z hz,h,W.far]
  intro hh
  have he : A.placed W z = 800 := by rcases hh with rfl|rfl;exact hl;exact hr
  apply IsMaxOn.localize
  intro x hx
  rw [he]
  have hx' := W.onto hx
  rw [← square_eq] at hx'
  exact (A.below hx'.1 hx'.2).trans (A.ceiling hx'.2)

end Crest
end Paired
