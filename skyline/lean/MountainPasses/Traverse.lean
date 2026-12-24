import MountainPasses.Ridge

noncomputable section
open Set Filter Topology
open scoped Real ContDiff

namespace MountainPasses.Skyline.Ridge


/-! What can a walker do by changing depth?
There are two different questions: matching the grades of the marked spans,
and tracing the continuous projected outline everywhere. -/

variable {y x : ℝ}

theorem near_weight (hy : y ∈ band) (hw : -1/2 ≤ y) : n y ≤ 3/16 := by
  unfold n
  rcases le_total y 0 with h|h
  · have hs : y^2 ≤ 1/4 := by nlinarith
    have hp := mul_le_mul hs (show 1-y ≤ 3/2 by linarith)
      (by linarith : 0 ≤ 1-y) (by norm_num : (0:ℝ) ≤ 1/4)
    linarith
  · have hq : y*(1-y) ≤ 1/4 := by nlinarith [sq_nonneg (y-1/2)]
    linarith [mul_le_mul_of_nonneg_left hq h,hy.2]

theorem far_weight (hy : y ∈ band) (hw : y ≤ 1/2) : f y ≤ 3/16 := by
  have hn : -y ∈ band := ⟨by linarith [hy.2],by linarith [hy.1]⟩
  convert near_weight hn (by linarith) using 1
  unfold n f
  ring

theorem mix_ge (hy : y ∈ band) {a b c s : ℝ} (ha : s ≤ a) (hb : s ≤ b) (hc : s ≤ c) :
    s ≤ mix y a b c := by
  obtain ⟨hn,hm,hf,hs⟩ := weights hy
  have e := congrArg (fun t => t*s) hs
  unfold mix
  dsimp only at e
  linarith [mul_le_mul_of_nonneg_left ha hn, mul_le_mul_of_nonneg_left hb hm,
    mul_le_mul_of_nonneg_left hc hf]

theorem A_start (y : ℝ) : ground 130 y = mix y 46 34 27 := by
  norm_num [ground,nearLine,midLine,farLine,onA (by norm_num : (130 : ℝ) ≤ 230),ramp]

theorem A_end (y : ℝ) : ground 230 y = mix y 104 69 58 := by
  norm_num [ground,nearLine,midLine,farLine,onA (le_refl (230 : ℝ)),ramp]

theorem B_end (y : ℝ) : ground 490 y = mix y 120 203 169 := by
  norm_num [ground,nearLine,midLine,farLine,onB (by norm_num : (490 : ℝ) ∈ Icc 390 490),ramp]

theorem C_start (y : ℝ) : ground 705 y = mix y 205 255 255 := by
  norm_num [ground,nearLine,midLine,farLine,onC (le_refl (705 : ℝ)),ramp]

theorem C_end (y : ℝ) : ground 805 y = mix y 245 235 313 := by
  norm_num [ground,nearLine,midLine,farLine,onC (by norm_num : (705 : ℝ) ≤ 805),ramp]

theorem A_bounds (hy : y ∈ band) (hw : -1/2 ≤ y) :
    ground 230 y ≤ 69 + 35*(3/16) := by
  rw [A_end,mix]
  obtain ⟨_,_,hf,hs⟩ := weights hy
  linarith [near_weight hy hw]

theorem C_bounds (hy : y ∈ band) (hw : y ≤ 1/2) :
    ground 805 y ≤ 245 + 68*(3/16) := by
  rw [C_end,mix]
  obtain ⟨_,hm,_,hs⟩ := weights hy
  linarith [far_weight hy hw]

/-- The depth strip is [-1,1]. Even an arbitrarily chosen graph must cover
more than half its width to gain 53 metres on both A and C. -/
theorem lateral_travel {Y : ℝ → ℝ} (hy : ∀ t ∈ Icc (130:ℝ) 805, Y t ∈ band)
    (ha : 53 ≤ riseA (walk Y)) (hc : 53 ≤ riseC (walk Y)) :
    Y 230 < -1/2 ∧ 1/2 < Y 805 ∧ 1 < Y 805 - Y 230 := by
  have ha₀ : 27 ≤ ground 130 (Y 130) := by
    rw [A_start]
    exact mix_ge (hy _ (by norm_num)) (by norm_num) (by norm_num) le_rfl
  have hc₀ : 205 ≤ ground 705 (Y 705) := by
    rw [C_start]
    exact mix_ge (hy _ (by norm_num)) le_rfl (by norm_num) (by norm_num)
  unfold riseA walk at ha
  unfold riseC walk at hc
  have h₁ : Y 230 < -1/2 := by
    by_contra! h
    linarith [A_bounds (hy 230 (by norm_num)) h]
  have h₂ : 1/2 < Y 805 := by
    by_contra! h
    linarith [C_bounds (hy 805 (by norm_num)) h]
  exact ⟨h₁,h₂,by linarith⟩

theorem gain_of_angle {L z : ℝ} (hl : 100 ≤ L) (ha : π/6 ≤ angle (z/L)) :
    53 ≤ z := by
  have lt := thirty_degrees.1.trans_le ha
  have h := (lt_div_iff₀ (by linarith : 0 < L)).mp (Real.arctan_strictMono.lt_iff_lt.mp lt)
  linarith

/-- The map lengths of the two traverses may be larger than 100 metres. -/
theorem lateral_angle {Y : ℝ → ℝ} (hy : ∀ t ∈ Icc (130:ℝ) 805, Y t ∈ band)
    {L₁ L₂ : ℝ} (hl₁ : 100 ≤ L₁) (hl₂ : 100 ≤ L₂)
    (ha : π/6 ≤ angle (riseA (walk Y) / L₁)) (hc : π/6 ≤ angle (riseC (walk Y) / L₂)) :
    1 < Y 805 - Y 230 :=
  (lateral_travel hy (gain_of_angle hl₁ ha) (gain_of_angle hl₂ hc)).2.2

/-- The far profile stays at least 17 m below the envelope throughout
the strip. This includes the smooth join between A and B. -/
theorem far_gap (hx : x ∈ Icc (130:ℝ) 490) : 17 ≤ sky x - farLine x := by
  rcases le_total x 390 with h|h
  · have hs : t₂ x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    have h₁ : 0 ≤ t₁ x := Real.smoothTransition.nonneg _
    have h₂ : t₁ x ≤ 1 := Real.smoothTransition.le_one _
    have ht : 17 ≤ nearLine x - farLine x := by
      unfold nearLine farLine profile ramp
      rw [hs]
      nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr hx.1),
        mul_nonneg h₁ (sub_nonneg.mpr h)]
    exact ht.trans (sub_le_sub (majorants x).1 le_rfl)
  · have hb : x ∈ Icc (390:ℝ) 490 := ⟨h,hx.2⟩
    rw [skyB hb,midLine,farLine,onB hb,onB hb]
    unfold ramp
    linarith

/-- A continuous curve crossing a rectangle, with arbitrary backtracking,
meets at least one of three sides of a separating broken line. -/
theorem broken_line {X Y : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hX : ContinuousOn X (Icc 0 1)) (hY : ContinuousOn Y (Icc 0 1))
    (h₀ : X 0 ≤ a) (h₁ : b ≤ X 1) :
    ∃ t ∈ Icc (0:ℝ) 1, (X t = a ∧ c ≤ Y t) ∨ (X t = b ∧ Y t ≤ c) ∨
      (X t ∈ Icc a b ∧ Y t = c) := by
  let g := fun t => max (X t - b) (min (X t - a) (Y t - c))
  have hg : ContinuousOn g (Icc 0 1) :=
    (hX.sub continuousOn_const).sup ((hX.sub continuousOn_const).inf (hY.sub continuousOn_const))
  have hzero : 0 ∈ Icc (g 0) (g 1) := by
    exact ⟨max_le (sub_nonpos.mpr (h₀.trans hab))
      ((min_le_left _ _).trans (sub_nonpos.mpr h₀)),
      (sub_nonneg.mpr h₁).trans (le_max_left _ _)⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hg hzero
  refine ⟨t,ht,?_⟩
  change max (X t - b) (min (X t - a) (Y t - c)) = 0 at he
  have hb : X t ≤ b := sub_nonpos.mp ((le_max_left _ _).trans_eq he)
  have ha : a ≤ X t := by
    by_contra! hn
    exact (max_lt (sub_neg.mpr (hn.trans_le hab))
      (lt_of_le_of_lt (min_le_left _ _) (sub_neg.mpr hn))).ne he
  rcases lt_trichotomy (Y t) c with h|h|h
  · right; left
    exact ⟨hb.eq_or_lt.resolve_right (fun h' => (max_lt (sub_neg.mpr h')
      (lt_of_le_of_lt (min_le_right _ _) (sub_neg.mpr h))).ne he),h.le⟩
  · exact Or.inr (Or.inr ⟨⟨ha,hb⟩,h⟩)
  · left
    refine ⟨(ha.eq_or_lt.resolve_right ?_).symm,h.le⟩
    intro h'
    exact (lt_of_lt_of_le (lt_min (sub_pos.mpr h') (sub_pos.mpr h))
      (le_max_right _ _)).ne' he


/-- The near section can supply the outline all the way to the changeover. -/
theorem first_active (hx : x ∈ Icc (130:ℝ) 390) : sky x = nearLine x := by
  have hs : t₂ x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith [hx.2])
  have h₁ : 0 ≤ t₁ x := Real.smoothTransition.nonneg _
  have h₂ : t₁ x ≤ 1 := Real.smoothTransition.le_one _
  have hmn : midLine x ≤ nearLine x := by
    unfold midLine nearLine profile ramp
    rw [hs]
    nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr hx.1),
      mul_nonneg h₁ (sub_nonneg.mpr hx.2)]
  have hf := far_gap (show x ∈ Icc (130:ℝ) 490 from ⟨hx.1,by linarith [hx.2]⟩)
  rw [skyline,← max_assoc,max_eq_left hmn] at hf ⊢
  exact max_eq_left (by
    by_contra! h
    rw [max_eq_right h.le] at hf
    linarith)

theorem middle_dominates (hx : x ∈ Icc (490:ℝ) 705) :
    farLine x ≤ midLine x ∧ 50 ≤ midLine x - nearLine x := by
  have hs : t₁ x = 1 := Real.smoothTransition.one_of_one_le (by linarith [hx.1])
  have h₁ : 0 ≤ t₂ x := Real.smoothTransition.nonneg _
  have h₂ : t₂ x ≤ 1 := Real.smoothTransition.le_one _
  unfold nearLine midLine farLine profile ramp
  rw [hs]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr hx.1),
    mul_nonneg h₁ (sub_nonneg.mpr hx.2)]

theorem second_active (hx : x ∈ Icc (390:ℝ) 705) : sky x = midLine x := by
  rcases le_total x 490 with h|h
  · exact skyB ⟨hx.1,h⟩
  obtain ⟨hf,hn⟩ := middle_dominates ⟨h,hx.2⟩
  rw [skyline,max_eq_left hf,max_eq_right (show nearLine x ≤ midLine x by linarith)]

theorem near_gap (hx : x ∈ Icc (490:ℝ) 805) : 50 ≤ sky x - nearLine x := by
  rcases le_total x 705 with h|h
  · exact (middle_dominates ⟨hx.1,h⟩).2.trans (sub_le_sub (majorants x).2.1 le_rfl)
  rw [skyC ⟨h,hx.2⟩,nearLine,farLine,onC h,onC h]
  unfold ramp
  linarith

/-- All points at normalized depth 2/3 fall at least 100/27 m short
of the skyline. -/
theorem depth_barrier (hx : x ∈ Icc (130:ℝ) 805) :
    100/27 ≤ sky x - ground x (2/3) := by
  obtain ⟨hn,hm,hf⟩ := majorants x
  unfold ground mix n m f
  rcases le_total x 490 with h|h
  · linarith [far_gap ⟨hx.1,h⟩]
  · linarith [near_gap ⟨h,hx.2⟩]

theorem gap_left (hy : y ∈ band) (hw : 2/3 ≤ y) :
    100/27 ≤ sky 490 - ground 490 y := by
  have he : sky 490 = 203 := by
    rw [skyB (by norm_num)]
    norm_num [midLine,onB (by norm_num : (490:ℝ) ∈ Icc 390 490),ramp]
  have hm : m y ≤ 5/9 := by unfold m; nlinarith
  obtain ⟨hn,_,_,hs⟩ := weights hy
  rw [B_end,mix]
  linarith

theorem gap_right (hy : y ∈ band) (hw : y ≤ 2/3) :
    100/27 ≤ sky 805 - ground 805 y := by
  have he : sky 805 = 313 := by
    rw [skyC (by norm_num)]
    norm_num [farLine,onC (by norm_num : (705:ℝ) ≤ 805),ramp]
  have hf : f y ≤ 1/2 := by
    rcases le_total y (1/2) with h|h
    · linarith [far_weight hy h]
    have hm : 5/9 ≤ m y := by unfold m; nlinarith
    linarith [(weights hy).1,(weights hy).2.2.2]
  rw [C_end,mix]
  linarith [(weights hy).2.1,(weights hy).2.2.2]

/-- No continuous walk reproduces the entire skyline. End depths are free,
and the walk may backtrack or even leave the horizontal interval. -/
theorem unavoidable_gap {X Y : ℝ → ℝ}
    (hX : ContinuousOn X (Icc 0 1)) (hY : ContinuousOn Y (Icc 0 1))
    (hb : ∀ t ∈ Icc (0:ℝ) 1, Y t ∈ band)
    (h₀ : X 0 ≤ 490) (h₁ : 805 ≤ X 1) :
    ∃ t ∈ Icc (0:ℝ) 1, 100/27 ≤ sky (X t) - ground (X t) (Y t) := by
  obtain ⟨t,ht,h⟩ := broken_line (c := 2/3) (by norm_num) hX hY h₀ h₁
  refine ⟨t,ht,?_⟩
  rcases h with ⟨he,h⟩|⟨he,h⟩|⟨h,he⟩
  · rw [he]; exact gap_left (hb t ht) h
  · rw [he]; exact gap_right (hb t ht) h
  · rw [he]; exact depth_barrier ⟨by linarith [h.1],h.2⟩

end MountainPasses.Skyline.Ridge
