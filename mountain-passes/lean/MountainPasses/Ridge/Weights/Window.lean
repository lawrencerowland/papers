import MountainPasses.Ridge.Weights.Slices

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal ComplexConjugate
namespace MountainPasses.Ridge

namespace Window
variable {H : XY → ℝ} {p : XY} {x y a b : ℝ} {A : Set XY}

def speed (H : XY → ℝ) (p : XY) := fderiv ℝ H p (0,1)
def walk (H : XY → ℝ) (x y : ℝ) := H (x,y)

theorem speed_sm (h : ContDiffAt ℝ ∞ H p) : ContDiffAt ℝ ∞ (speed H) p :=
  (Jet.dsm h).clm_apply contDiffAt_const

theorem walk_d (h : ContDiffAt ℝ ∞ H (x,y)) :
    HasDerivAt (walk H x) (speed H (x,y)) y :=
  (Jet.d h).hasFDerivAt.comp_hasDerivAt (l := H) (l' := fderiv ℝ H (x,y)) y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id' _))

def Usable (H : XY → ℝ) (A : Set XY) (x a b : ℝ) :=
  (∀ y ∈ Icc a b, (x,y) ∈ A ∧ ContDiffAt ℝ ∞ H (x,y)) ∧
  ((∀ y ∈ Icc a b, 0 < speed H (x,y)) ∨ (∀ y ∈ Icc a b, speed H (x,y) < 0))

theorem Usable.ne (h : Usable H A x a b) (hy : y ∈ Icc a b) :
    speed H (x,y) ≠ 0 := h.2.elim (fun hh => (hh _ hy).ne') (fun hh => (hh _ hy).ne)

theorem Usable.cont (h : Usable H A x a b) : ContinuousOn (walk H x) (Icc a b) :=
  fun _ hy => (walk_d (h.1 _ hy).2).continuousAt.continuousWithinAt

theorem Usable.strict (h : Usable H A x a b) :
    StrictMonoOn (walk H x) (Icc a b) ∨ StrictAntiOn (walk H x) (Icc a b) := by
  rcases h.2 with ht|ht
  · left
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) h.cont
    intro t ht'
    rw [(walk_d (h.1 t (interior_subset ht')).2).deriv]
    exact ht _ (interior_subset ht')
  right
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) h.cont
  intro t ht'
  rw [(walk_d (h.1 t (interior_subset ht')).2).deriv]
  exact ht _ (interior_subset ht')

theorem Usable.between (h : Usable H A x a b) (hy : y ∈ Ioo a b) :
    min (H (x,a)) (H (x,b)) < H (x,y) ∧ H (x,y) < max (H (x,a)) (H (x,b)) := by
  have hl := left_mem_Icc.mpr (hy.1.trans hy.2).le
  have hr := right_mem_Icc.mpr (hy.1.trans hy.2).le
  have hm := Ioo_subset_Icc_self hy
  rcases h.strict with hh|hh
  · exact ⟨min_lt_of_left_lt (hh hl hm hy.1),lt_max_of_lt_right (hh hm hr hy.2)⟩
  exact ⟨min_lt_of_right_lt (hh hm hr hy.2),lt_max_of_lt_left (hh hl hm hy.1)⟩

structure Box (H : XY → ℝ) (A : Set XY) (p : XY) where
  a : ℝ
  b : ℝ
  mid : p.2 ∈ Ioo a b
  cross : ContDiffBump p.1
  height : ContDiffBump (H p)
  use : ∀ x ∈ closedBall p.1 cross.rOut, Usable H A x a b
  low : ∀ x ∈ closedBall p.1 cross.rOut, min (H (x,a)) (H (x,b)) < H p - height.rOut
  high : ∀ x ∈ closedBall p.1 cross.rOut, H p + height.rOut < max (H (x,a)) (H (x,b))

theorem neighbourhood (h : ∀ᶠ z in 𝓝 p, z ∈ A ∧ ContDiffAt ℝ ∞ H z)
    (hd : speed H p ≠ 0) :
    ∃ a b, p.2 ∈ Ioo a b ∧ ∀ᶠ x in 𝓝 p.1, Usable H A x a b := by
  have hc := (speed_sm (mem_of_mem_nhds h).2).continuousAt
  have he : ∃ s ∈ 𝓝 p, (∀ z ∈ s, z ∈ A ∧ ContDiffAt ℝ ∞ H z) ∧
      ((∀ z ∈ s, 0 < speed H z) ∨ (∀ z ∈ s, speed H z < 0)) := by
    rcases lt_or_gt_of_ne hd with hl|hl
    · exact ⟨_,inter_mem h (hc.eventually (gt_mem_nhds hl)),fun _ hz => hz.1,.inr fun _ hz => hz.2⟩
    exact ⟨_,inter_mem h (hc.eventually (lt_mem_nhds hl)),fun _ hz => hz.1,.inl fun _ hz => hz.2⟩
  obtain ⟨s,hs,hu,hv⟩ := he
  obtain ⟨r,hr,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  refine ⟨p.2-r,p.2+r,⟨by linarith,by linarith⟩,?_⟩
  filter_upwards [closedBall_mem_nhds p.1 hr] with x hx
  have hy (y) (hy : y ∈ Icc (p.2-r) (p.2+r)) : (x,y) ∈ s := by
    apply hh
    rw [mem_closedBall,Prod.dist_eq,max_le_iff]
    exact ⟨hx,by rw [Real.dist_eq,abs_le];constructor <;> linarith [hy.1,hy.2]⟩
  exact ⟨fun y h => hu _ (hy y h),hv.imp (fun h y t => h _ (hy y t)) (fun h y t => h _ (hy y t))⟩

def bump (s : ℝ) {r : ℝ} (hr : 0 < r) : ContDiffBump s :=
  ⟨r/2,r,by linarith,by linarith⟩

theorem exists_box (hc : Continuous H)
    (h : ∀ᶠ z in 𝓝 p, z ∈ A ∧ ContDiffAt ℝ ∞ H z) (hd : speed H p ≠ 0) :
    Nonempty (Box H A p) := by
  obtain ⟨a,b,hm,hu⟩ := neighbourhood h hd
  obtain ⟨h1,h2⟩ := (mem_of_mem_nhds hu).between hm
  let d := min (H p-min (H (p.1,a)) (H (p.1,b))) (max (H (p.1,a)) (H (p.1,b))-H p)/2
  have hp : 0 < d := half_pos (lt_min (sub_pos.mpr h1) (sub_pos.mpr h2))
  have hl : min (H (p.1,a)) (H (p.1,b)) < H p-d := by
    have he : 2*d ≤ H p-min (H (p.1,a)) (H (p.1,b)) := by
      rw [show 2*d = 2*(min (H p-min (H (p.1,a)) (H (p.1,b)))
        (max (H (p.1,a)) (H (p.1,b))-H p)/2) from rfl,mul_div_cancel₀ _ two_ne_zero]
      exact min_le_left _ _
    linarith
  have hr : H p+d < max (H (p.1,a)) (H (p.1,b)) := by
    have he : 2*d ≤ max (H (p.1,a)) (H (p.1,b))-H p := by
      unfold d
      rw [mul_div_cancel₀ _ two_ne_zero]
      exact min_le_right _ _
    linarith
  have ca : ContinuousAt (fun x => H (x,a)) p.1 := hc.continuousAt.comp (continuousAt_id.prodMk continuousAt_const)
  have cb : ContinuousAt (fun x => H (x,b)) p.1 := hc.continuousAt.comp (continuousAt_id.prodMk continuousAt_const)
  obtain ⟨r,hp',hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hu.and (((ca.min cb).eventually (gt_mem_nhds hl)).and ((ca.max cb).eventually (lt_mem_nhds hr))))
  exact ⟨a,b,hm,bump _ hp',bump _ hp,fun _ hx => (hh hx).1,fun _ hx => (hh hx).2.1,
    fun _ hx => (hh hx).2.2⟩

end Window
end MountainPasses.Ridge
