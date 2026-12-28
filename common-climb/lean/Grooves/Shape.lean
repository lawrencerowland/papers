import Grooves.Profile
import Climb.Positions

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Climb
namespace Grooves

local notation "S" => Real.smoothTransition
variable {x y z t : ℝ} (B : Pulse)

/-- Centre of a column. The sign is constant in either summit neighbourhood. -/
def centre (x : ℝ) := S (1/2+x) - S (1/2-x)
def off (x y : ℝ) := y-centre x
def rad (x y : ℝ) := (x^2-1)^2+(off x y)^2
def crown (x : ℝ) := 401 + 399 * (centre x)^2 - (x^2-1)^2
def plain (x y : ℝ) := crown x - (off x y)^2
def loss (x y : ℝ) := B.b (rad x y)*(1-off x y/√(rad x y))
def groundModel (x y : ℝ) := plain x y - loss B x y
def hill (p : Plane) := edge p.1 * edge p.2 * groundModel B p.1 p.2

theorem centre_odd (x : ℝ) : centre (-x) = -centre x := by
  simp only [centre,sub_neg_eq_add,← sub_eq_add_neg]
  ring

theorem centre_bound (x : ℝ) : |centre x| ≤ 1 := by
  unfold centre
  rw [abs_le]
  constructor <;> linarith [smoothTransition.le_one (1/2+x),smoothTransition.nonneg (1/2+x),
    smoothTransition.le_one (1/2-x),smoothTransition.nonneg (1/2-x)]

theorem centre_right (hx : 1/2 ≤ x) : centre x = 1 := by
  rw [centre,smoothTransition.one_of_one_le (by linarith : 1 ≤ 1/2+x),
    smoothTransition.zero_of_nonpos (by linarith : 1/2-x ≤ 0),sub_zero]

theorem centre_left (hx : x ≤ -1/2) : centre x = -1 := by
  linarith [centre_odd x,centre_right (show 1/2 ≤ -x by linarith)]

theorem centre_mono : Monotone centre := by
  intro a b h
  exact sub_le_sub (smoothTransition.monotone (by linarith : 1/2+a ≤ 1/2+b))
    (smoothTransition.monotone (by linarith : 1/2-b ≤ 1/2-a))

theorem centre_zero : centre 0 = 0 := by simp [centre]

@[fun_prop] theorem centre_smooth : ContDiff ℝ ∞ centre := by
  have hs : ContDiff ℝ ∞ S := smoothTransition.contDiff
  unfold centre
  fun_prop

@[fun_prop] theorem radius_smooth : ContDiff ℝ ∞ (fun p : Plane => rad p.1 p.2) := by
  unfold rad off
  fun_prop

theorem rad_neg (x y : ℝ) : rad (-x) (-y) = rad x y := by
  unfold rad off
  rw [centre_odd]
  ring

theorem rad_v : off x y ^ 2 ≤ rad x y := le_add_of_nonneg_left (sq_nonneg _)
theorem rad_u : (x^2-1)^2 ≤ rad x y := le_add_of_nonneg_right (sq_nonneg _)
theorem rad_nn (x y : ℝ) : 0 ≤ rad x y := (sq_nonneg _).trans rad_v

theorem off_le (x y : ℝ) : |off x y| ≤ √(rad x y) := Real.abs_le_sqrt rad_v

theorem loss_bounds (x y : ℝ) :
    0 ≤ loss B x y ∧ loss B x y ≤ 2 * B.b (rad x y) := by
  have h : |off x y/√(rad x y)| ≤ 1 := by
    rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    by_cases h : rad x y = 0
    · simp [h]
    exact (div_le_iff₀ (Real.sqrt_pos.mpr (lt_of_le_of_ne (rad_nn x y) (Ne.symm h)))).mpr
      (by simpa using off_le x y)
  unfold loss
  rw [abs_le] at h
  constructor
  · exact mul_nonneg (B.bounds _).1 (by linarith)
  rw [mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith) (B.bounds _).1

theorem loss_zero (h : 1/32 ≤ rad x y) : loss B x y = 0 := by
  rw [loss,B.high _ h,zero_mul]

theorem loss_axis (h : x = -1 ∨ x = 1) (hv : 0 ≤ off x y) : loss B x y = 0 := by
  by_cases hv0 : off x y = 0
  · have hr : rad x y = 0 := by rcases h with rfl|rfl <;> norm_num [rad,hv0]
    rw [loss,hr,B.low _ (by norm_num),zero_mul]
  have hr : rad x y = off x y ^ 2 := by rcases h with rfl|rfl <;> norm_num [rad]
  rw [loss,hr,Real.sqrt_sq hv,div_self hv0,sub_self,mul_zero]

theorem smooth_loss : ContDiff ℝ ∞ (fun p : Plane => loss B p.1 p.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hr : rad p.1 p.2 = 0
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    have hl : ∀ᶠ z : Plane in 𝓝 p, rad z.1 z.2 < 1/200 :=
      radius_smooth.continuous.continuousAt.eventually
        (gt_mem_nhds (show rad p.1 p.2 < 1/200 by rw [hr];norm_num))
    filter_upwards [hl] with z hz
    rw [loss,B.low _ hz.le,zero_mul]
  have huv : ContDiff ℝ ∞ (fun p : Plane => off p.1 p.2) := by unfold off;fun_prop
  have pos : 0 < rad p.1 p.2 := lt_of_le_of_ne (rad_nn _ _) (Ne.symm hr)
  exact (B.smooth.comp radius_smooth).contDiffAt.mul (contDiffAt_const.sub
    (huv.contDiffAt.div (radius_smooth.contDiffAt.sqrt hr) (Real.sqrt_pos.mpr pos).ne'))

theorem smooth : ContDiff ℝ ∞ (hill B) := by
  have hp : ContDiff ℝ ∞ (fun p : Plane => plain p.1 p.2) := by
    unfold plain off crown
    fun_prop
  exact ((Climb.edge_smooth.comp contDiff_fst).mul (Climb.edge_smooth.comp contDiff_snd)).mul
    (hp.sub (smooth_loss B))

theorem close_to_centre (h : rad x y ≤ 1/16) :
    1/2 ≤ |x| ∧ |x| ≤ 1.6 ∧ |off x y| ≤ 1/4 ∧ |y| ≤ 1.6 := by
  have hu := (rad_u.trans h)
  have hv := (rad_v.trans h)
  have h1 : |x^2-1| ≤ 1/4 := by nlinarith [sq_abs (x^2-1), abs_nonneg (x^2-1)]
  have h2 : |off x y| ≤ 1/4 := by nlinarith [sq_abs (off x y), abs_nonneg (off x y)]
  refine ⟨?_,?_,h2,?_⟩
  · nlinarith [sq_abs x,abs_nonneg x,(abs_le.mp h1).1]
  · nlinarith [sq_abs x,(abs_le.mp h1).2]
  calc
    |y| = |off x y + centre x| := by rw [off,sub_add_cancel]
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith [centre_bound x]

theorem uncut (hx : |x| ≤ 1.6) (hy : |y| ≤ 1.6) :
    hill B (x,y) = plain x y - loss B x y := by
  simp only [hill,edge_one hx,edge_one hy,one_mul,groundModel]

theorem cap (h : rad x y ≤ 1/16) :
    hill B (x,y) = 800-rad x y-loss B x y := by
  obtain ⟨ha,hb,_,hc⟩ := close_to_centre h
  have h1 : centre x ^ 2 = 1 := by
    rcases le_abs.mp ha with ht|ht
    · rw [centre_right ht,one_pow]
    rw [centre_left (by linarith)]
    norm_num
  rw [uncut B hb hc,plain,crown,h1,rad]
  ring

end Grooves
