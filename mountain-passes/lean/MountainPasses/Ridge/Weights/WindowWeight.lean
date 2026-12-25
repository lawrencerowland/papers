import MountainPasses.Ridge.Weights.Window

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal ComplexConjugate
namespace MountainPasses.Ridge

namespace Window
variable {H : XY → ℝ} {p : XY} {x y a b : ℝ} {A : Set XY}

namespace Box
variable (B : Box H A p) {q : XY}

def rect (B : Box H A p) := closedBall p.1 B.cross.rOut ×ˢ Icc B.a B.b

def wt (B : Box H A p) (q : XY) :=
  if q.2 ∈ Icc B.a B.b then B.cross q.1 * (|speed H q| * B.height (H q)) else 0

theorem inclusion : B.rect ⊆ A := fun _ hq => ((B.use _ hq.1).1 _ hq.2).1
theorem closed : IsClosed B.rect := isClosed_closedBall.prod isClosed_Icc
theorem centre : p ∈ B.rect :=
  ⟨mem_closedBall_self B.cross.rOut_pos.le,Ioo_subset_Icc_self B.mid⟩

theorem zero (hq : q ∉ B.rect) : B.wt q = 0 := by
  unfold wt
  split
  next hh =>
    have he : B.cross.rOut ≤ dist q.1 p.1 := le_of_not_ge fun h => hq ⟨h,hh⟩
    rw [B.cross.zero_of_le_dist he,zero_mul]
  rfl

theorem off (hq : q ∉ B.rect) : B.wt =ᶠ[𝓝 q] fun _ => 0 := by
  filter_upwards [B.closed.isOpen_compl.mem_nhds hq] with z hz
  exact B.zero hz

theorem positive : 0 < B.wt p := by
  have ht := (B.use _ B.centre.1).ne B.centre.2
  rw [wt,if_pos B.centre.2,B.cross.one_of_mem_closedBall (mem_closedBall_self B.cross.rIn_pos.le),
    B.height.one_of_mem_closedBall (mem_closedBall_self B.height.rIn_pos.le),one_mul,mul_one]
  exact abs_pos.mpr ht

theorem nn (z : XY) : 0 ≤ B.wt z := by
  unfold wt
  split
  · exact mul_nonneg B.cross.nonneg (mul_nonneg (abs_nonneg _) B.height.nonneg)
  exact le_rfl

theorem between (hx : x ∈ closedBall p.1 B.cross.rOut)
    (hy : dist y (H p) ≤ B.height.rOut) :
    min (H (x,B.a)) (H (x,B.b)) < y ∧ y < max (H (x,B.a)) (H (x,B.b)) := by
  rw [Real.dist_eq,abs_le] at hy
  constructor
  · linarith [B.low x hx,hy.1]
  linarith [B.high x hx,hy.2]

theorem endpoint (hx : x ∈ closedBall p.1 B.cross.rOut) (hy : y = B.a ∨ y = B.b) :
    B.height.rOut < dist (H (x,y)) (H p) := by
  by_contra! h
  obtain ⟨h1,h2⟩ := B.between hx h
  rcases hy with rfl|rfl <;> simp only [min_lt_iff,lt_max_iff] at h1 h2 <;> grind

theorem smooth (hc : Continuous H) : ContDiff ℝ ∞ B.wt := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hh : q ∈ B.rect
  · by_cases hq : q.2 ∈ Ioo B.a B.b
    · have he := ((B.use _ hh.1).1 _ hh.2).2
      have hs : ContDiffAt ℝ ∞ (fun z => |speed H z|) q := by
        simpa only [Real.norm_eq_abs] using (speed_sm he).norm ℝ ((B.use _ hh.1).ne hh.2)
      have ht := (B.cross.contDiff (n := ⊤)).contDiffAt.comp q contDiffAt_fst
      apply (ht.mul (hs.mul ((B.height.contDiff (n := ⊤)).contDiffAt.comp q he))).congr_of_eventuallyEq
      filter_upwards [continuousAt_snd.preimage_mem_nhds (isOpen_Ioo.mem_nhds hq)] with z hz
      exact if_pos (Ioo_subset_Icc_self hz)
    have he : q.2 = B.a ∨ q.2 = B.b := by
      have hl := hh.2
      simp only [mem_Icc,mem_Ioo] at hl hq
      grind
    have hh' : B.height.rOut < dist (H q) (H p) := B.endpoint hh.1 he
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(hc.continuousAt.dist continuousAt_const).eventually (lt_mem_nhds hh')] with z hz
    simp [wt,B.height.zero_of_le_dist (show B.height.rOut ≤ dist (H z) (H p) from le_of_lt hz)]
  exact contDiffAt_const.congr_of_eventuallyEq (B.off hh)

theorem inside (hx : x ∈ closedBall p.1 B.cross.rOut) (hy : B.height y ≠ 0) :
    y ∈ walk H x '' Icc B.a B.b := by
  have hh : dist y (H p) ≤ B.height.rOut :=
    le_of_not_ge (fun h => hy (B.height.zero_of_le_dist h))
  obtain ⟨h1,h2⟩ := B.between hx hh
  have he : B.a ≤ B.b := (B.mid.1.trans B.mid.2).le
  have hm := (B.use x hx).cont
  rw [← uIcc_of_le he] at hm ⊢
  exact intermediate_value_uIcc hm ⟨h1.le,h2.le⟩

end Box
end Window
end MountainPasses.Ridge
