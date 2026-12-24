import Paired.Profile
/-! Strict monotonicity of all four arms of each terrain. -/
noncomputable section
open Set Filter Topology Real TwoSummits
open scoped ContDiff
namespace Paired.Layout
open Sard
variable {S : Set ℝ} (B : Layout S) (s : S) {y : ℝ}

def spot (u : ℝ) := smoothTransition (1-16*u^2)
def track (y : ℝ) := spot (y-1) - spot (y+1)

theorem spot_smooth : ContDiff ℝ ∞ spot := by
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  unfold spot
  fun_prop

theorem track_smooth : ContDiff ℝ ∞ track := by
  have hs := spot_smooth
  unfold track
  fun_prop

theorem track_abs (y : ℝ) : |track y| ≤ 1 := by
  unfold track spot
  exact abs_le.mpr ⟨by linarith [smoothTransition.nonneg (1-16*(y-1)^2),
    smoothTransition.le_one (1-16*(y+1)^2)],by
    linarith [smoothTransition.nonneg (1-16*(y+1)^2),smoothTransition.le_one (1-16*(y-1)^2)]⟩

theorem spot_even (u : ℝ) : spot |u| = spot u := by simp [spot,sq_abs]
theorem spot_zero (h : 1/4 ≤ |y|) : spot y = 0 :=
  smoothTransition.zero_of_nonpos (by nlinarith [sq_abs y])
theorem spot_origin : spot 0 = 1 := by simp [spot]
theorem track_left : track (-1) = -1 := by
  rw [track,spot_zero (y := -1-1) (by norm_num),neg_add_cancel,spot_origin]
  ring
theorem track_right : track 1 = 1 := by
  rw [track,spot_zero (y := 1+1) (by norm_num),sub_self,spot_origin,sub_zero]

theorem track_later (hy : 0 ≤ y) : track y = spot (y-1) := by
  rw [track,spot_zero (y := y+1) (by linarith [le_abs_self (y+1)]),sub_zero]

theorem track_off (hy : 0 ≤ y) (h : 1/4 ≤ |y-1|) : track y = 0 := by
  rw [track_later hy,spot_zero h]

theorem track_follows (hy : 0 ≤ y) :
    track y = spot (Slide.radius (B.t s) y) := by
  rw [track_later hy,Slide.radius,spot_even]
  by_cases hh : |y-1| ≤ 1/3
  · rw [Slide.unchanged (B.good s) hh]
  have hk : ¬ |Slide.undo (B.t s) y-1| ≤ 1/3 := by
    intro h
    have he := Slide.stays (B.t s) h
    rw [Slide.inv'] at he
    exact hh (he.symm ▸ h)
  rw [spot_zero (y := y-1) (by linarith),spot_zero (by linarith)]

theorem level : B.R s (B.b s) = s.val := by
  rw [← B.part_up s (left_mem_Icc.mpr (B.bl s))]
  simp [B.H_at]
theorem top_level : B.R s 1 = 800 :=
  ((B.part_far s (show (1:ℝ) ∈ Icc (B.l s) (B.r s) from
    ⟨(B.lq s).le,(B.qr s).le⟩)).symm.trans (Slide.peak _ (B.good s)))

theorem down_in (hy : y ∈ Icc B.a (B.b s)) :
    B.L+B.a-y ∈ Icc 0 B.L := by
  have h := (B.ht s).1
  have h' := (B.ht s).2
  unfold b at hy
  constructor <;> linarith [hy.1,hy.2]

theorem down_strict : StrictAntiOn (B.R s) (Icc B.a (B.b s)) := by
  intro y hy z hz h
  rw [← B.part_down s hy,← B.part_down s hz]
  exact B.H_mono (B.down_in s hz) (B.down_in s hy) (by linarith)

theorem up_in (hy : y ∈ Icc (B.b s) (B.l s)) :
    B.t s+y-B.b s ∈ Icc 0 B.L := by
  have h := (B.ht s).1
  have h' := (B.ht s).2
  rw [B.left_length s] at hy
  constructor <;> linarith [hy.1,hy.2]

theorem up_strict : StrictMonoOn (B.R s) (Icc (B.b s) (B.l s)) := by
  intro y hy z hz h
  rw [← B.part_up s hy,← B.part_up s hz]
  exact B.H_mono (B.up_in s hy) (B.up_in s hz) (by linarith)

theorem rear_in (hy : y ∈ Icc (B.r s) (B.e s)) :
    B.L+B.r s-y ∈ Icc 0 B.L := by
  have h := (B.ht s).1
  have h' := (B.ht s).2
  rw [B.rear_length s] at hy
  constructor <;> linarith [hy.1,hy.2]

theorem rear_strict : StrictAntiOn (B.R s) (Icc (B.r s) (B.e s)) := by
  intro y hy z hz h
  rw [← B.part_rear s hy,← B.part_rear s hz]
  exact B.H_mono (B.rear_in s hz) (B.rear_in s hy) (by linarith)

theorem slow_in (hy : y ∈ Icc (B.e s) B.d) :
    (B.d-y)/3 ∈ Icc 0 B.L := by
  have h := (B.ht s).1
  have h' := (B.ht s).2
  unfold e at hy
  constructor <;> linarith [hy.1,hy.2]

theorem slow_strict : StrictAntiOn (B.R s) (Icc (B.e s) B.d) := by
  intro y hy z hz h
  rw [← B.part_slow s hy,← B.part_slow s hz]
  exact B.H_mono (B.slow_in s hz) (B.slow_in s hy) (by linarith)

theorem falling : StrictAntiOn (B.R s) (Icc (-1) (B.b s)) :=
  anti_join B.start.le (B.ab s) (down_on (B.part_slope s) B.start B.hM) (B.down_strict s)
theorem rising : StrictMonoOn (B.R s) (Icc (B.b s) 1) :=
  mono_join (B.bl s) (B.lq s).le (B.up_strict s)
    ((Slide.rises (B.good s) B.hM (B.qr s).le).congr ((B.part_far s).mono
      (Icc_subset_Icc le_rfl (B.qr s).le)))

theorem last_arm : StrictAntiOn (B.R s) (Icc 1 2) := by
  refine anti_join (B.qr s).le ((B.rd s).trans B.last.le) ?_
    (anti_join (B.rd s) B.last.le
      (anti_join (B.re s) (B.ed s) (B.rear_strict s) (B.slow_strict s))
      (down_on (B.part_tail s) B.last B.hm))
  exact (Slide.falls (B.good s) B.hM (B.lq s).le).congr
    ((B.part_far s).mono (Icc_subset_Icc (B.lq s).le le_rfl))

def crest : Crest where
  R := B.R s
  p := track
  k := B.k
  b := B.b s
  q := 1
  smoothR := B.R_smooth s
  smoothP := track_smooth
  curvature := B.curv
  centre := B.centre s
  rear := by norm_num
  near0 := start_at (B.part_near s) (by norm_num)
  far0 := end_at (B.part_tail s) B.last
  near800 := end_at (B.part_near s) (by norm_num)
  far800 := B.top_level s
  p0 := track_left
  p1 := track_right
  rangeP := fun y _ => track_abs y
  base := by rw [B.level];exact (B.valid.bounds s.property).1
  rise₁ := up_on (B.part_near s) (by norm_num) (by norm_num)
  fall₁ := B.falling s
  rise₂ := B.rising s
  fall₂ := B.last_arm s

def terrain := (B.crest s).hill
theorem formula (x y : ℝ) : B.terrain s (x,y) = filled B.k (track y) (B.R s y) x := rfl
theorem admissible : Admissible (B.terrain s) := (B.crest s).admissible ((B.crest s).fixed rfl)
theorem pass : bestPass (B.terrain s) = s.val :=
  ((B.crest s).pass ((B.crest s).fixed rfl)).trans (B.level s)
theorem descent (C : ℝ) :
    (∃ X Y, Walk X Y ∧ Within (fun t => B.terrain s (X t,Y t)) C) ↔ 800-s.val ≤ C := by
  rw [← B.level s]
  exact (B.crest s).descent ((B.crest s).fixed rfl) C

end Paired.Layout
