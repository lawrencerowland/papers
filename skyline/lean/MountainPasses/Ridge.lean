import MountainPasses.Skyline

noncomputable section
open Set Filter Topology
open scoped Real ContDiff

namespace MountainPasses.Skyline.Ridge


/-! A smooth realization of the three marked spans in the ridge diagram.
x is in metres across the view. y is a normalized depth coordinate.
At y = -1, 0, 1 the three longitudinal sections are reproduced exactly. -/

def band : Set ℝ := Icc (-1) 1
def n (y : ℝ) := y^2 * (1-y) / 2
def m (y : ℝ) := 1-y^2
def f (y : ℝ) := y^2 * (1+y) / 2
def mix (y a b c : ℝ) := n y * a + m y * b + f y * c

variable {x y : ℝ}

theorem weights (hy : y ∈ band) :
    0 ≤ n y ∧ 0 ≤ m y ∧ 0 ≤ f y ∧ n y + m y + f y = 1 := by
  have h₁ : 0 ≤ 1-y := sub_nonneg.mpr hy.2
  have h₂ : 0 ≤ 1+y := by linarith [hy.1]
  unfold n m f
  exact ⟨by positivity,by nlinarith [mul_nonneg h₁ h₂],by positivity,by ring⟩

@[simp] theorem mix_near (a b c : ℝ) : mix (-1) a b c = a := by
  norm_num [mix,n,m,f]
@[simp] theorem mix_middle (a b c : ℝ) : mix 0 a b c = b := by
  norm_num [mix,n,m,f]
@[simp] theorem mix_far (a b c : ℝ) : mix 1 a b c = c := by
  norm_num [mix,n,m,f]

theorem mix_le (hy : y ∈ band) {a b c s : ℝ} (ha : a ≤ s) (hb : b ≤ s) (hc : c ≤ s) :
    mix y a b c ≤ s := by
  obtain ⟨hn,hm,hf,hs⟩ := weights hy
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha hn)
    (mul_le_mul_of_nonneg_left hb hm)) (mul_le_mul_of_nonneg_left hc hf)).trans_eq ?_
  rw [← add_mul,← add_mul,hs,one_mul]

theorem mix_max (a b c : ℝ) :
    IsGreatest ((fun y => mix y a b c) '' band) (max a (max b c)) := by
  constructor
  · have ha : (-1 : ℝ) ∈ band := by norm_num [band]
    have hb : (0 : ℝ) ∈ band := by norm_num [band]
    have hc : (1 : ℝ) ∈ band := by norm_num [band]
    rcases le_total (max b c) a with h|h
    · rw [max_eq_left h]
      exact ⟨-1,ha,mix_near _ _ _⟩
    rw [max_eq_right h]
    rcases le_total c b with h'|h'
    · rw [max_eq_left h']
      exact ⟨0,hb,mix_middle _ _ _⟩
    · rw [max_eq_right h']
      exact ⟨1,hc,mix_far _ _ _⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact mix_le hy (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))

/-- The three 100 m spans have gaps in which to make smooth transitions. -/
def t₁ (x : ℝ) := Real.smoothTransition ((x-230)/160)
def t₂ (x : ℝ) := Real.smoothTransition ((x-490)/215)
def ramp (start level rise x : ℝ) := level + rise * ((x-start)/100)
def profile (a u b v c w x : ℝ) :=
  (1-t₁ x) * ramp 130 a u x + (t₁ x-t₂ x) * ramp 390 b v x + t₂ x * ramp 705 c w x

def nearLine := profile 46 58 145 (-25) 205 40
def midLine := profile 34 35 145 58 255 (-20)
def farLine := profile 27 31 128 41 255 58
def ground (x y : ℝ) := mix y (nearLine x) (midLine x) (farLine x)
def sky := outline ground band

theorem smooth₁ : ContDiff ℝ ∞ t₁ := by
  exact Real.smoothTransition.contDiff.comp
    (show ContDiff ℝ ∞ (fun x : ℝ => (x-230)/160) by fun_prop)

theorem smooth₂ : ContDiff ℝ ∞ t₂ := by
  exact Real.smoothTransition.contDiff.comp
    (show ContDiff ℝ ∞ (fun x : ℝ => (x-490)/215) by fun_prop)

theorem profile_smooth (a u b v c w : ℝ) : ContDiff ℝ ∞ (profile a u b v c w) := by
  have h1 := smooth₁
  have h2 := smooth₂
  unfold profile ramp
  fun_prop

theorem ground_smooth : ContDiff ℝ ∞ (Function.uncurry ground) := by
  have hn : ContDiff ℝ ∞ nearLine := profile_smooth ..
  have hm : ContDiff ℝ ∞ midLine := profile_smooth ..
  have hf : ContDiff ℝ ∞ farLine := profile_smooth ..
  change ContDiff ℝ ∞ (fun p : ℝ × ℝ => ground p.1 p.2)
  unfold ground mix n m f
  fun_prop

theorem skyline (x : ℝ) : sky x = max (nearLine x) (max (midLine x) (farLine x)) :=
  (mix_max (nearLine x) (midLine x) (farLine x)).csSup_eq

theorem majorants (x : ℝ) : nearLine x ≤ sky x ∧ midLine x ≤ sky x ∧ farLine x ≤ sky x := by
  rw [skyline]
  exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

theorem ground_le (x : ℝ) (hy : y ∈ band) : ground x y ≤ sky x :=
  mix_le hy (majorants x).1 (majorants x).2.1 (majorants x).2.2

theorem timeA (hx : x ≤ 230) : t₁ x = 0 ∧ t₂ x = 0 :=
  ⟨Real.smoothTransition.zero_of_nonpos (by linarith),
   Real.smoothTransition.zero_of_nonpos (by linarith)⟩

theorem timeB (hx : x ∈ Icc (390 : ℝ) 490) : t₁ x = 1 ∧ t₂ x = 0 :=
  ⟨Real.smoothTransition.one_of_one_le (by linarith [hx.1]),
   Real.smoothTransition.zero_of_nonpos (by linarith [hx.2])⟩

theorem timeC (hx : 705 ≤ x) : t₁ x = 1 ∧ t₂ x = 1 :=
  ⟨Real.smoothTransition.one_of_one_le (by linarith),
   Real.smoothTransition.one_of_one_le (by linarith)⟩

theorem onA (hx : x ≤ 230) (a u b v c w : ℝ) :
    profile a u b v c w x = ramp 130 a u x := by
  simp [profile,(timeA hx).1,(timeA hx).2]

theorem onB (hx : x ∈ Icc (390:ℝ) 490) (a u b v c w : ℝ) :
    profile a u b v c w x = ramp 390 b v x := by
  simp [profile,(timeB hx).1,(timeB hx).2]

theorem onC (hx : 705 ≤ x) (a u b v c w : ℝ) :
    profile a u b v c w x = ramp 705 c w x := by
  simp [profile,(timeC hx).1,(timeC hx).2]

/-- All three 100 m spans of the outline are straight and rise by 58 m,
but each has a different active transverse position. -/
theorem skyA (hx : x ∈ Icc (130:ℝ) 230) : sky x = nearLine x := by
  rw [skyline, max_eq_left]
  apply max_le
  all_goals
    simp only [nearLine,midLine,farLine,onA hx.2,ramp]
    linarith [hx.1]

theorem skyB (hx : x ∈ Icc (390:ℝ) 490) : sky x = midLine x := by
  rw [skyline, max_eq_left (a := midLine x) (b := farLine x), max_eq_right]
  all_goals
    simp only [nearLine,midLine,farLine,onB hx,ramp]
    linarith [hx.1]

theorem skyC (hx : x ∈ Icc (705:ℝ) 805) : sky x = farLine x := by
  rw [skyline, max_eq_right (a := midLine x) (b := farLine x), max_eq_right]
  all_goals
    simp only [nearLine,midLine,farLine,onC hx.1,ramp]
    linarith [hx.1]

def riseA (g : ℝ → ℝ) := g 230 - g 130
def riseB (g : ℝ → ℝ) := g 490 - g 390
def riseC (g : ℝ → ℝ) := g 805 - g 705

theorem sky_rises : riseA sky = 58 ∧ riseB sky = 58 ∧ riseC sky = 58 := by
  unfold riseA riseB riseC
  rw [skyA (right_mem_Icc.mpr (by norm_num)), skyA (left_mem_Icc.mpr (by norm_num)),
    skyB (right_mem_Icc.mpr (by norm_num)), skyB (left_mem_Icc.mpr (by norm_num)),
    skyC (right_mem_Icc.mpr (by norm_num)), skyC (left_mem_Icc.mpr (by norm_num))]
  unfold nearLine midLine farLine
  rw [onA (by norm_num : (230:ℝ) ≤ 230),onA (by norm_num : (130:ℝ) ≤ 230),
    onB (by norm_num : (490:ℝ) ∈ Icc (390:ℝ) 490),onB (by norm_num : (390:ℝ) ∈ Icc (390:ℝ) 490),
    onC (by norm_num : (705:ℝ) ≤ 805),onC (by norm_num : (705:ℝ) ≤ 705)]
  norm_num [ramp]

def parallel (y x : ℝ) := ground x y

theorem rise_table (y : ℝ) :
    riseA (parallel y) = mix y 58 35 31 ∧
    riseB (parallel y) = mix y (-25) 58 41 ∧
    riseC (parallel y) = mix y 40 (-20) 58 := by
  unfold riseA riseB riseC parallel ground nearLine midLine farLine
  simp only [onA (by norm_num : (230:ℝ) ≤ 230),onA (by norm_num : (130:ℝ) ≤ 230),
    onB (by norm_num : (490:ℝ) ∈ Icc (390:ℝ) 490),onB (by norm_num : (390:ℝ) ∈ Icc (390:ℝ) 490),
    onC (by norm_num : (705:ℝ) ≤ 805),onC (by norm_num : (705:ℝ) ≤ 705)]
  unfold mix ramp
  constructor
  · ring
  constructor <;> ring

/-- In this code a pitch is counted as difficult when it gains at least
50 m in its 100 m of horizontal span. This threshold is below 30 degrees. -/
def AtMostOne (g : ℝ → ℝ) :=
  (50 ≤ riseA g → riseB g < 50 ∧ riseC g < 50) ∧
  (50 ≤ riseB g → riseC g < 50)

theorem forces_weight (hy : y ∈ band) :
    (50 ≤ riseA (parallel y) → 1/2 < n y) ∧
    (50 ≤ riseB (parallel y) → 1/2 < m y) ∧
    (50 ≤ riseC (parallel y) → 1/2 < f y) := by
  obtain ⟨hn,hm,hf,hs⟩ := weights hy
  obtain ⟨ha,hb,hc⟩ := rise_table y
  rw [ha,hb,hc]
  unfold mix
  exact ⟨fun h => by linarith,fun h => by linarith,fun h => by linarith⟩

theorem one_pitch (hy : y ∈ band) : AtMostOne (parallel y) := by
  obtain ⟨hn,hm,hf,hs⟩ := weights hy
  obtain ⟨ha,hb,hc⟩ := forces_weight hy
  exact ⟨fun h => ⟨lt_of_not_ge (fun h' => by linarith [ha h,hb h']),
    lt_of_not_ge (fun h' => by linarith [ha h,hc h'])⟩,
    fun h => lt_of_not_ge (fun h' => by linarith [hb h,hc h'])⟩

theorem infill_reversal :
    riseB (parallel (-1)) = -25 ∧
    riseB (fill ground band (fun _ => -1)) = 83 ∧ riseB sky = 58 := by
  have hn : riseB (parallel (-1)) = -25 := (rise_table (-1)).2.1.trans (mix_near ..)
  refine ⟨hn,?_,sky_rises.2.1⟩
  have hs := sky_rises.2.1
  unfold riseB fill parallel sky at *
  linarith

theorem thirty_degrees :
    angle (53/100) < π/6 ∧ π/6 < angle (58/100) := by
  have hp := Real.pi_pos
  have he : Real.arctan (1 / √3) = π/6 := by
    rw [← Real.tan_pi_div_six]
    exact Real.arctan_tan (by linarith) (by linarith)
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hs' := Real.sqrt_nonneg 3
  have pos : (0:ℝ) < √3 := by positivity
  rw [← he]
  constructor
  · exact Real.arctan_strictMono ((lt_div_iff₀ pos).mpr (by nlinarith))
  · apply Real.arctan_strictMono
    apply (div_lt_iff₀ pos).mpr
    nlinarith [sq_nonneg (√3 - 50/29)]

/-- A walk allowed to cross between depth positions in the gaps can meet
all the hard sections. This corrects a possible overreading of one_pitch. -/
def switching (x : ℝ) := -1 + t₁ x + t₂ x

theorem switching_smooth : ContDiff ℝ ∞ switching :=
  (contDiff_const.add smooth₁).add smooth₂

theorem switching_inside (x : ℝ) : switching x ∈ band := by
  have h₁ : 0 ≤ t₁ x := Real.smoothTransition.nonneg _
  have h₂ : 0 ≤ t₂ x := Real.smoothTransition.nonneg _
  have h₃ : t₁ x ≤ 1 := Real.smoothTransition.le_one _
  have h₄ : t₂ x ≤ 1 := Real.smoothTransition.le_one _
  unfold switching
  exact ⟨by linarith, by linarith⟩

def walk (y : ℝ → ℝ) (x : ℝ) := ground x (y x)

theorem switching_on :
    EqOn (walk switching) sky (Icc 130 230) ∧
    EqOn (walk switching) sky (Icc 390 490) ∧
    EqOn (walk switching) sky (Icc 705 805) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    simp [walk,ground,switching,(timeA hx.2).1,(timeA hx.2).2, skyA hx]
  · intro x hx
    simp [walk,ground,switching,(timeB hx).1,(timeB hx).2,skyB hx]
  · intro x hx
    simp [walk,ground,switching,(timeC hx.1).1,(timeC hx.1).2,skyC hx]

theorem switching_all :
    riseA (walk switching) = 58 ∧ riseB (walk switching) = 58 ∧
      riseC (walk switching) = 58 := by
  obtain ⟨ha,hb,hc⟩ := switching_on
  unfold riseA riseB riseC
  rw [ha (right_mem_Icc.mpr (by norm_num)),ha (left_mem_Icc.mpr (by norm_num)),
    hb (right_mem_Icc.mpr (by norm_num)),hb (left_mem_Icc.mpr (by norm_num)),
    hc (right_mem_Icc.mpr (by norm_num)),hc (left_mem_Icc.mpr (by norm_num))]
  exact sky_rises

end MountainPasses.Skyline.Ridge
