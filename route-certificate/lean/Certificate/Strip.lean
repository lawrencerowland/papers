import Certificate.Jump

noncomputable section
open Set Metric Filter Topology Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account Can)
open Water.Wrap Water.Spiral Water.Trade
namespace Route.Gate.Sample

variable {ε δ x y u s t a b c d : ℝ} {N : Ruler} {n : ℕ}


local notation "S" => Real.smoothTransition

/-- a is chosen to exclude the finitely many positive sampled ordinates.
The second sill at δ is lower by ε except at the narrow opening. -/
structure Small (a δ ε : ℝ) : Prop where
  pos : 0 < δ
  inside : δ < a
  cap : a < 0.05
  lower : 0 < ε
  upper : ε ≤ 1
  gap : ∀ y ∈ Icc δ (2*a), ε ≤ S y - S (y-δ)

theorem Small.ap (h : Small a δ ε) : 0 < a := h.pos.trans h.inside

theorem can_lower (hδ : 0 < δ) (hi : δ < a) (ha : a < 0.05) {z : ℝ} (hz : 0 < z) :
    ∃ ε < z, Small a δ ε := by
  have hc : Continuous (fun y : ℝ => S y-S (y-δ)) :=
    smoothTransition.continuous.sub
      (smoothTransition.continuous.comp (continuous_id.sub continuous_const))
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc δ (2*a)).Nonempty from ⟨δ,le_rfl,by linarith⟩) hc.continuousOn
  have hp : 0 < S t-S (t-δ) := sub_pos.mpr
    (step_strict ⟨by linarith [ht.1],by linarith [ht.2]⟩
      ⟨by linarith [ht.1],by linarith [ht.2]⟩ (by linarith))
  obtain ⟨ε,he,h⟩ := exists_between
    (lt_min hz (lt_min (zero_lt_one : (0:ℝ) < 1) hp))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  exact ⟨ε,h₁,hδ,hi,ha,he,h₃.le,fun y hy => h₄.le.trans (hm hy)⟩

def sign (x : ℝ) := (sill 0 x - 394)/6
def weight (a y : ℝ) := 1-ramp a (2*a) y

def altered (a δ ε x y : ℝ) := column 0 x y +
  (top 1 x - sill 0 x)*(S (y-δ)-S y)*weight a y +
  ε*(sign x * ramp 0 δ y * weight a y)

def hill (a δ ε : ℝ) (p : Plane) := edge p.1 * altered a δ ε p.1 p.2

def mapHill (n : ℕ) (a δ ε : ℝ) := hill a δ ε ∘ (wind n).map

theorem smooth_hill (a δ ε : ℝ) : ContDiff ℝ ∞ (hill a δ ε) := by
  have hs : ContDiff ℝ ∞ S := smoothTransition.contDiff
  unfold hill altered weight sign column sill
  fun_prop

theorem sign_range (x : ℝ) : sign x ∈ Icc (-1:ℝ) 1 := by
  obtain ⟨ha,hb⟩ := Climb.Ring.bump_range (x-1.5)
  simp only [sign,sill,mem_Icc]
  constructor <;> linarith

theorem below (h : Small a δ ε) (x : ℝ) (hy : y ≤ 0) :
    altered a δ ε x y = column 0 x y := by
  rw [altered,smoothTransition.zero_of_nonpos hy,
    smoothTransition.zero_of_nonpos (by linarith [h.pos] : y-δ ≤ 0),before h.pos hy]
  ring

theorem above (h : Small a δ ε) (x : ℝ) (hy : 2*a ≤ y) :
    altered a δ ε x y = column 0 x y := by
  rw [altered,weight,after (by linarith [h.ap] : a < 2*a) hy]
  ring

theorem thin_row (h : Small a δ ε) (x : ℝ) (hy : y ∈ Icc (0:ℝ) δ) :
    altered a δ ε x y = sill 0 x+ε*sign x*ramp 0 δ y := by
  rw [altered,weight,before (by linarith [h.ap] : a < 2*a) (hy.2.trans h.inside.le),
    north 0 x (show y ∈ Icc (0:ℝ) 1 from ⟨hy.1,by linarith [hy.2,h.inside,h.cap]⟩),
    smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy.2)]
  ring

theorem shifted_sill (h : Small a δ ε) (x : ℝ) :
    altered a δ ε x δ = sill 0 x + ε*sign x := by
  rw [thin_row h x ⟨h.pos.le,le_rfl⟩,after h.pos le_rfl,mul_one]

theorem up_start (h : Small a δ ε) (hx : 0 < sign x) :
    StrictMonoOn (altered a δ ε x) (Icc 0 δ) := by
  intro s hs t ht hst
  rw [thin_row h x hs,thin_row h x ht]
  exact add_lt_add_left (mul_lt_mul_of_pos_left (ramp_strict h.pos hs ht hst)
    (mul_pos h.lower hx)) _

theorem down_start (h : Small a δ ε) (hx : sign x < 0) :
    StrictAntiOn (altered a δ ε x) (Icc 0 δ) := by
  intro s hs t ht hst
  rw [thin_row h x hs,thin_row h x ht]
  exact add_lt_add_left (mul_lt_mul_of_neg_left (ramp_strict h.pos hs ht hst)
    (mul_neg_of_pos_of_neg h.lower hx)) _

end Route.Gate.Sample
