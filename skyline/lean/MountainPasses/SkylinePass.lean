import MountainPasses.Traverse
import Mathlib.Analysis.NormedSpace.Connected

noncomputable section
open Set Filter Topology
open scoped Real ContDiff

namespace MountainPasses.Skyline.Ridge


/-! The least possible maximum vertical shortfall from the skyline.
The endpoints (130,-1) and (805,1) are fixed. An extra transverse depression
of depth d ≥ 0 preserves all longitudinal grades and the entire outline. -/

def hollow (y : ℝ) := (27/2) * n y * Real.smoothTransition (3*y/2)
def terrain (d x y : ℝ) := ground x y - d * hollow y
def strip (d limit : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc 130 805 ∧ p.2 ∈ band ∧ sky p.1 - terrain d p.1 p.2 ≤ limit}

variable {d x y : ℝ}

theorem hollow_zero (hy : y ≤ 0) : hollow y = 0 := by
  simp [hollow,Real.smoothTransition.zero_of_nonpos (show 3*y/2 ≤ 0 by linarith)]

@[simp] theorem hollow_one : hollow 1 = 0 := by norm_num [hollow,n]

theorem hollow_barrier : hollow (2/3) = 1 := by
  norm_num [hollow,n,Real.smoothTransition.one_of_one_le (show (1:ℝ) ≤ 3*(2/3)/2 by norm_num),
    Real.smoothTransition.one]

theorem hollow_positive (hy : y ∈ band) : 0 ≤ hollow y :=
  mul_nonneg (mul_nonneg (by norm_num) (weights hy).1) (Real.smoothTransition.nonneg _)

theorem n_bound (hy : 0 ≤ y) : n y ≤ 2/27 := by
  have he : 2/27 - n y = ((1:ℝ)/3 + y) * (y-2/3)^2 / 2 := by unfold n; ring
  exact sub_nonneg.mp (he.symm ▸ (show 0 ≤ ((1:ℝ)/3+y) * (y-2/3)^2 / 2 by positivity))

theorem hollow_le (hy : y ∈ band) : hollow y ≤ 1 := by
  rcases le_total y 0 with h|h
  · rw [hollow_zero h]; norm_num
  unfold hollow
  refine (mul_le_of_le_one_right (mul_nonneg (by norm_num) (weights hy).1)
    (Real.smoothTransition.le_one _)).trans ?_
  linarith [n_bound h]

theorem terrain_smooth (d : ℝ) : ContDiff ℝ ∞ (Function.uncurry (terrain d)) := by
  have hg := ground_smooth
  have hh : ContDiff ℝ ∞ (fun y : ℝ => Real.smoothTransition (3*y/2)) :=
    Real.smoothTransition.contDiff.comp (show ContDiff ℝ ∞ (fun y : ℝ => 3*y/2) by fun_prop)
  have hf : ContDiff ℝ ∞ hollow := by
    exact (contDiff_const.mul (show ContDiff ℝ ∞ n by unfold n; fun_prop)).mul hh
  exact hg.sub (contDiff_const.mul (hf.comp contDiff_snd))

theorem same_grade (d a b y : ℝ) :
    grade (fun x => terrain d x y) a b = grade (parallel y) a b := by
  unfold grade terrain parallel
  rw [sub_sub_sub_cancel_right]

theorem same_outline (hd : 0 ≤ d) (x : ℝ) : outline (terrain d) band x = sky x := by
  apply IsGreatest.csSup_eq
  constructor
  · rw [skyline]
    rcases le_total (max (midLine x) (farLine x)) (nearLine x) with h|h
    · rw [max_eq_left h]
      exact ⟨-1,by norm_num [band],by simp [terrain,ground,hollow_zero (by norm_num : (-1:ℝ) ≤ 0)]⟩
    rw [max_eq_right h]
    rcases le_total (farLine x) (midLine x) with h'|h'
    · rw [max_eq_left h']
      exact ⟨0,by norm_num [band],by simp [terrain,ground,hollow_zero le_rfl]⟩
    · rw [max_eq_right h']
      exact ⟨1,by norm_num [band],by simp [terrain,ground]⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact (sub_le_self _ (mul_nonneg hd (hollow_positive hy))).trans (ground_le x hy)

theorem forced {limit : ℝ} (h : JoinedIn (strip d limit) (130,-1) (805,1)) :
    100/27 + d ≤ limit := by
  obtain ⟨γ,hγ⟩ := h
  obtain ⟨p,⟨t,rfl⟩,hy⟩ := (isPreconnected_range γ.continuous).intermediate_value
    (show ((130:ℝ),(-1:ℝ)) ∈ range γ from ⟨0,γ.source⟩)
    (show ((805:ℝ),(1:ℝ)) ∈ range γ from ⟨1,γ.target⟩)
    continuous_snd.continuousOn (show (2/3:ℝ) ∈ Icc (-1:ℝ) 1 by norm_num)
  obtain ⟨hx,_,hl⟩ := hγ t
  change (γ t).2 = 2/3 at hy
  rw [terrain,hy,hollow_barrier,mul_one] at hl
  linarith [depth_barrier hx]

theorem straight {s : Set (ℝ × ℝ)} {a b : ℝ} {p : ℝ → ℝ × ℝ} (hab : a ≤ b)
    (hp : Continuous p) (hs : ∀ t ∈ Icc a b, p t ∈ s) : JoinedIn s (p a) (p b) := by
  have H := (convex_Icc (𝕜 := ℝ) a b).isPathConnected ⟨_,left_mem_Icc.mpr hab⟩
  refine ((H.joinedIn a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab)).map hp).mono ?_
  rintro _ ⟨t,ht,rfl⟩
  exact hs t ht

theorem first_turn (hy : y ∈ Icc (-1:ℝ) 0) :
    sky 390 - ground 390 y ≤ 34/27 := by
  have he : sky 390 - ground 390 y = 17 * n (-y) := by
    rw [skyB (by norm_num)]
    simp only [ground,nearLine,midLine,farLine,onB (by norm_num : (390:ℝ) ∈ Icc 390 490),
      mix,n,m,f,ramp]
    ring
  rw [he]; linarith [n_bound (neg_nonneg.mpr hy.2)]

theorem second_turn (hy : y ∈ Icc (0:ℝ) 1) :
    sky 705 - ground 705 y ≤ 100/27 := by
  have he : sky 705 - ground 705 y = 50 * n y := by
    rw [skyC (by norm_num),C_start]
    simp only [farLine,onC (le_refl (705:ℝ)),mix,n,m,f,ramp]
    ring
  rw [he]; linarith [n_bound hy.1]

theorem in_strip (hd : 0 ≤ d) (hx : x ∈ Icc (130:ℝ) 805) (hy : y ∈ band)
    (hle : sky x - ground x y ≤ 100/27) :
    (x,y) ∈ strip d (100/27+d) := by
  refine ⟨hx,hy,?_⟩
  change sky x - (ground x y - d*hollow y) ≤ 100/27+d
  linarith [mul_le_of_le_one_right hd (hollow_le hy)]

/-- Three longitudinal pieces and two sideways moves attain the bound. -/
theorem attainable (hd : 0 ≤ d) :
    JoinedIn (strip d (100/27+d)) (130,-1) (805,1) := by
  let T := strip d (100/27+d)
  have a : JoinedIn T (130,-1) (390,-1) := by
    apply straight (p := fun x => (x,-1)) (a := 130) (b := 390) (by norm_num) (by fun_prop)
    intro x hx
    apply in_strip hd ⟨hx.1,by linarith [hx.2]⟩ (by norm_num [band])
    rw [first_active hx,ground,mix_near]; norm_num
  have b : JoinedIn T (390,-1) (390,0) := by
    apply straight (p := fun y => (390,y)) (a := -1) (b := 0) (by norm_num) (by fun_prop)
    intro y hy
    exact in_strip hd (by norm_num) ⟨hy.1,hy.2.trans zero_le_one⟩
      ((first_turn hy).trans (by norm_num))
  have c : JoinedIn T (390,0) (705,0) := by
    apply straight (p := fun x => (x,0)) (a := 390) (b := 705) (by norm_num) (by fun_prop)
    intro x hx
    apply in_strip hd ⟨by linarith [hx.1],by linarith [hx.2]⟩ (by norm_num [band])
    rw [second_active hx,ground,mix_middle]; norm_num
  have e : JoinedIn T (705,0) (705,1) := by
    apply straight (p := fun y => (705,y)) (a := 0) (b := 1) (by norm_num) (by fun_prop)
    intro y hy
    exact in_strip hd (by norm_num) ⟨by linarith [hy.1],hy.2⟩ (second_turn hy)
  have g : JoinedIn T (705,1) (805,1) := by
    apply straight (p := fun x => (x,1)) (a := 705) (b := 805) (by norm_num) (by fun_prop)
    intro x hx
    apply in_strip hd ⟨by linarith [hx.1],hx.2⟩ (by norm_num [band])
    rw [skyC hx,ground,mix_far]; norm_num
  exact (((a.trans b).trans c).trans e).trans g

theorem exact_gap (hd : 0 ≤ d) (limit : ℝ) :
    JoinedIn (strip d limit) (130,-1) (805,1) ↔ 100/27 + d ≤ limit := by
  refine ⟨forced,fun hl => (attainable hd).mono ?_⟩
  exact fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.trans hl⟩

/-- A family with identical side views and identical along-profile grades.
Every d gives a different least uniform deficit for the same two endpoints. -/
theorem same_view_different_cost (hd : 0 ≤ d) :
    ContDiff ℝ ∞ (Function.uncurry (terrain d)) ∧
    (∀ x, outline (terrain d) band x = sky x) ∧
    (∀ a b y, grade (fun x => terrain d x y) a b = grade (parallel y) a b) ∧
    (∀ L, JoinedIn (strip d L) (130,-1) (805,1) ↔ 100/27 + d ≤ L) :=
  ⟨terrain_smooth d,same_outline hd,same_grade d,exact_gap hd⟩

end MountainPasses.Skyline.Ridge
