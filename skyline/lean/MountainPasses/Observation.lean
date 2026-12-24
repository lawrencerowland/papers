import MountainPasses.Camera

noncomputable section
open Set
open scoped ContDiff

namespace MountainPasses.Skyline

/-! An arbitrary prescribed side outline S. Depth is measured in units
of the half-width of the strip. No smoothness of the maximiser is used. -/
namespace Observation

def interval : Set ℝ := Icc (-1) 1
def strip (S : ℝ → ℝ) (d x y : ℝ) := S x - d * (1 - y^2)

variable {d : ℝ}

theorem smooth {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S) (d : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (strip S d)) := by
  unfold Function.uncurry strip
  fun_prop

theorem parallel (S : ℝ → ℝ) (d a b y : ℝ) :
    grade (fun x => strip S d x y) a b = grade S a b := by
  unfold grade strip
  ring

theorem no_higher (S : ℝ → ℝ) (hd : 0 ≤ d) (x : ℝ) {y : ℝ} (hy : y ∈ interval) :
    strip S d x y ≤ S x := by
  have h : 0 ≤ 1 - y^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 + y by linarith [hy.1]) (sub_nonneg.mpr hy.2)]
  exact sub_le_self _ (mul_nonneg hd h)

theorem same_outline (S : ℝ → ℝ) (hd : 0 ≤ d) :
    outline (strip S d) interval = S := by
  funext x
  have hm : IsGreatest (strip S d x '' interval) (S x) := by
    constructor
    · exact ⟨1,by norm_num [interval],by simp [strip]⟩
    · rintro _ ⟨y,hy,rfl⟩
      exact no_higher S hd x hy
  exact hm.csSup_eq

/-- Even a backtracking traverse must realise the entire deficit.
X is completely arbitrary. Continuity of Y alone suffices. -/
theorem crossing (S X : ℝ → ℝ) (hd : 0 ≤ d) {Y : ℝ → ℝ}
    (hc : ContinuousOn Y (Icc 0 1)) (ha : Y 0 = -1) (hb : Y 1 = 1) :
    IsGreatest ((fun t => outline (strip S d) interval (X t) -
      strip S d (X t) (Y t)) '' Icc (0:ℝ) 1) d := by
  rw [same_outline S hd]
  constructor
  · obtain ⟨t, ht, hz⟩ := intermediate_value_Icc zero_le_one hc
      (show (0:ℝ) ∈ Icc (Y 0) (Y 1) by rw [ha,hb]; norm_num)
    exact ⟨t, ht, by simp [strip,hz]⟩
  · rintro _ ⟨t,_,rfl⟩
    dsimp [strip]
    nlinarith [mul_nonneg hd (sq_nonneg (Y t))]

/-- Heights that can be maintained on a path between two prescribed
points on the opposite edges of a strip with level rims. -/
def floors (c d a b : ℝ) : Set ℝ :=
  {h | ∃ X Y : ℝ → ℝ, ContinuousOn X (Icc 0 1) ∧ ContinuousOn Y (Icc 0 1) ∧
    X 0 = a ∧ X 1 = b ∧ Y 0 = -1 ∧ Y 1 = 1 ∧
    ∀ t ∈ Icc (0:ℝ) 1, Y t ∈ interval ∧ h ≤ strip (fun _ => c) d (X t) (Y t)}

theorem highest_floor (hd : 0 ≤ d) (c a b : ℝ) :
    IsGreatest (floors c d a b) (c - d) := by
  constructor
  · refine ⟨fun t => a + (b-a)*t, fun t => 2*t-1, by fun_prop, by fun_prop,
      by ring, by ring, by ring, by ring, ?_⟩
    intro t ht
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
      by dsimp [strip]; nlinarith [mul_nonneg hd (sq_nonneg (2*t-1))]⟩
  · rintro h ⟨X,Y,_,hc,_,_,ha,hb,hw⟩
    obtain ⟨t,ht,hz⟩ := intermediate_value_Icc zero_le_one hc
      (show (0:ℝ) ∈ Icc (Y 0) (Y 1) by rw [ha,hb]; norm_num)
    simpa [strip,hz] using (hw t ht).2

/-! A fan of positive ranges a to b. The same freedom persists when the
observation records the elevation angle from an eye at height H. -/

def scaled (a b r : ℝ) := 2 * (r-a) / (b-a) - 1
def fan (T : ℝ → ℝ) (H d a b φ r : ℝ) := H + r * strip T d φ (scaled a b r)

theorem fan_angle (T : ℝ → ℝ) (H φ : ℝ) (hd : 0 ≤ d) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) :
    IsGreatest ((fun r => Real.arctan (raySlope (fan T H d a b φ) H r)) '' Icc a b)
      (Real.arctan (T φ)) := by
  have he (r : ℝ) (hr : r ∈ Icc a b) :
      raySlope (fan T H d a b φ) H r = strip T d φ (scaled a b r) := by
    have hp := ha.trans_le hr.1
    unfold raySlope fan
    field_simp
    ring
  constructor
  · have ha' : a ∈ Icc a b := left_mem_Icc.mpr hab.le
    exact ⟨a,ha',by dsimp only; rw [he a ha']; simp [strip,scaled]⟩
  · rintro _ ⟨r,hr,rfl⟩
    dsimp only
    rw [he r hr]
    apply Real.arctan_mono
    apply no_higher T hd
    have h := sub_pos.mpr hab
    have hl := div_nonneg (show 0 ≤ 2 * (r-a) by linarith [hr.1]) h.le
    have hu : 2 * (r-a) / (b-a) ≤ 2 := (div_le_iff₀ h).mpr (by linarith [hr.2])
    exact ⟨by unfold scaled; linarith,by unfold scaled; linarith⟩

theorem fan_midpoint (T : ℝ → ℝ) (H d φ : ℝ) {a b : ℝ} (hab : a < b) :
    fan T H d a b φ ((a+b)/2) = H + ((a+b)/2) * (T φ - d) := by
  have h := sub_pos.mpr hab
  have he : scaled a b ((a+b)/2) = 0 := by unfold scaled; field_simp; ring
  simp [fan,he,strip]

end Observation

/-- A level chord with ranges 1 and 2 can have any prescribed negative
image grade. For k positive its endpoints lie above the eye. -/
theorem Camera.level_chord {δ : ℝ} (ha : 0 < Real.sin δ) (hb : 0 < Real.cos δ) (k : ℝ) :
    Camera.viewGrade δ 1 2 (4*k*Real.sin δ) (4*k*Real.sin δ) = -k := by
  rw [Camera.viewGrade,Camera.chord zero_lt_one zero_lt_one (by norm_num) ha hb]
  field_simp
  ring

end MountainPasses.Skyline
