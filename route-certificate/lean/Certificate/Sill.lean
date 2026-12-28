import Certificate.Terrain

noncomputable section
open Set Metric Filter Topology Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account Can)
namespace Route.Gate

variable {ε x y u s t a b c d : ℝ} {N : Ruler} {n : ℕ}

/-- The middle row has a 400 m opening centred at x=1.5 km.
On the central kilometre either side of the origin it is exactly 388-ε. -/
def sill (ε x : ℝ) := 388-ε+(12+ε)*Climb.Ring.bump (x-1.5)

local notation "S" => Real.smoothTransition

def column (ε x y : ℝ) :=
  sill ε x + (top (-1) x - sill ε x)*S (-y) + (top 1 x - sill ε x)*S y
  - top (-1) x*S (-y-1) - top 1 x*S (y-1)

def base (ε : ℝ) (p : Plane) := edge p.1 * column ε p.1 p.2

theorem smooth (ε : ℝ) : ContDiff ℝ ∞ (base ε) := by
  have ht : ContDiff ℝ ∞ S := smoothTransition.contDiff
  unfold base column sill
  fun_prop

theorem sill_range (he : ε ∈ Icc (0:ℝ) 1) (x : ℝ) :
    sill ε x ∈ Icc (387:ℝ) 400 := by
  obtain ⟨ha,hb⟩ := Climb.Ring.bump_range (x-1.5)
  simp only [sill,mem_Icc]
  constructor <;> nlinarith [he.1,he.2]

theorem sill_flat (ε : ℝ) (hx : 0.05 ≤ |x-1.5|) : sill ε x = 388-ε := by
  rw [sill,Climb.Ring.bump_off hx,mul_zero,add_zero]

theorem sill_centre (ε : ℝ) : sill ε 1.5 = 400 := by
  rw [sill,sub_self,Climb.Ring.bump_at]
  ring

theorem outer_south (ε x : ℝ) (hy : y ≤ -1) :
    column ε x y = top (-1) x*(1-S (-y-1)) := by
  unfold column
  rw [smoothTransition.one_of_one_le (by linarith : 1 ≤ -y),
    smoothTransition.zero_of_nonpos (by linarith : y ≤ 0),
    smoothTransition.zero_of_nonpos (by linarith : y-1 ≤ 0)]
  ring

theorem south (ε x : ℝ) (hy : y ∈ Icc (-1:ℝ) 0) :
    column ε x y = sill ε x + (top (-1) x - sill ε x)*S (-y) := by
  unfold column
  rw [smoothTransition.zero_of_nonpos hy.2,
    smoothTransition.zero_of_nonpos (by linarith [hy.1] : -y-1 ≤ 0),
    smoothTransition.zero_of_nonpos (by linarith [hy.2] : y-1 ≤ 0)]
  ring

theorem north (ε x : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
    column ε x y = sill ε x + (top 1 x - sill ε x)*S y := by
  unfold column
  rw [smoothTransition.zero_of_nonpos (neg_nonpos.mpr hy.1),
    smoothTransition.zero_of_nonpos (by linarith [hy.1] : -y-1 ≤ 0),
    smoothTransition.zero_of_nonpos (by linarith [hy.2] : y-1 ≤ 0)]
  ring

theorem outer_north (ε x : ℝ) (hy : 1 ≤ y) :
    column ε x y = top 1 x*(1-S (y-1)) := by
  unfold column
  rw [smoothTransition.one_of_one_le hy,
    smoothTransition.zero_of_nonpos (by linarith : -y ≤ 0),
    smoothTransition.zero_of_nonpos (by linarith : -y-1 ≤ 0)]
  ring

theorem rows (ε x : ℝ) :
    column ε x (-2) = 0 ∧ column ε x (-1) = top (-1) x ∧
    column ε x 0 = sill ε x ∧ column ε x 1 = top 1 x ∧ column ε x 2 = 0 := by
  rw [outer_south _ _ (by norm_num : (-2:ℝ) ≤ -1), outer_south _ _ le_rfl,
    north _ _ (by norm_num : (0:ℝ) ∈ Icc 0 1),outer_north _ _ le_rfl,
    outer_north _ _ (by norm_num : (1:ℝ) ≤ 2)]
  norm_num [smoothTransition.one_of_one_le,smoothTransition.zero_of_nonpos]

theorem row_mid (ε x : ℝ) : base ε (x,0) = edge x * sill ε x := by
  simp only [base,(rows ε x).2.2.1]

theorem south_down (he : ε ∈ Icc (0:ℝ) 1) (hx : x ∈ strip) :
    StrictAntiOn (column ε x) (Icc (-1:ℝ) 0) := by
  intro s hs t ht hst
  rw [south ε x ht,south ε x hs]
  apply add_lt_add_left
  have hp : 0 < top (-1) x - sill ε x := by linarith [(high hx okN).1,(sill_range he x).2]
  apply mul_lt_mul_of_pos_left _ hp
  exact step_strict ⟨by linarith [ht.2],by linarith [ht.1]⟩
    ⟨by linarith [hs.2],by linarith [hs.1]⟩ (by linarith)

theorem north_up (he : ε ∈ Icc (0:ℝ) 1) (hx : x ∈ strip) :
    StrictMonoOn (column ε x) (Icc (0:ℝ) 1) := by
  intro s hs t ht hst
  rw [north ε x hs,north ε x ht]
  apply add_lt_add_left
  exact mul_lt_mul_of_pos_left (step_strict hs ht hst)
    (by linarith [(high hx okP).1,(sill_range he x).2])

theorem outer_up (ε : ℝ) (hx : x ∈ strip) :
    StrictMonoOn (column ε x) (Icc (-2:ℝ) (-1)) := by
  intro s hs t ht hst
  rw [outer_south ε x hs.2,outer_south ε x ht.2]
  apply mul_lt_mul_of_pos_left _ (by linarith [(high hx okN).1])
  apply sub_lt_sub_left
  exact step_strict ⟨by linarith [ht.2],by linarith [ht.1]⟩
    ⟨by linarith [hs.2],by linarith [hs.1]⟩ (by linarith)

theorem outer_down (ε : ℝ) (hx : x ∈ strip) :
    StrictAntiOn (column ε x) (Icc (1:ℝ) 2) := by
  intro s hs t ht hst
  rw [outer_north ε x ht.1,outer_north ε x hs.1]
  apply mul_lt_mul_of_pos_left _ (by linarith [(high hx okP).1])
  apply sub_lt_sub_left
  exact step_strict ⟨by linarith [hs.1],by linarith [hs.2]⟩
    ⟨by linarith [ht.1],by linarith [ht.2]⟩ (by linarith)

end Route.Gate
