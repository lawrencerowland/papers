import Paired.Geometry

noncomputable section
open Set TwoSummits
namespace Paired

/-! A finite eye at (0,-F,E) facing positive y. For a pixel (u,v), the
point on its ray at depth y is (u*(F+y), y, E+v*(F+y)). We keep all
rays meeting the closed solid below the surface, including tangent rays. -/

def hits (deep : Bool) (F E : ℝ) (p : ℝ × ℝ) (t : ℝ) : Prop :=
  t ∈ strip ∧ p.1*(F+t) ∈ strip ∧
  E + p.2*(F+t) ≤ height deep (p.1*(F+t)) t

def picture (deep : Bool) (F E : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ y, hits deep F E p y}

def front (deep : Bool) (F E : ℝ) (p : ℝ × ℝ) (y : ℝ) : Prop :=
  hits deep F E p y ∧ ∀ z < y, ¬hits deep F E p z

variable {x y F E u v k z : ℝ} {deep : Bool}


/-- Every occupied pixel actually has a unique first contact. -/
theorem first_contact (deep : Bool) (F E : ℝ) (p : ℝ × ℝ) :
    p ∈ picture deep F E ↔ ∃! t, front deep F E p t := by
  constructor
  · rintro ⟨t,ht⟩
    let S := {y | hits deep F E p y}
    have hclosed : IsClosed S := by
      let X := fun y : ℝ => p.1*(F+y)
      have hX : Continuous X := by unfold X; fun_prop
      have hh := (smooth deep).continuous.comp
        (hX.prodMk (show Continuous (id : ℝ → ℝ) from continuous_id))
      have hv : Continuous (fun y : ℝ => E+p.2*(F+y)) := by fun_prop
      have closed : IsClosed strip := isClosed_Icc
      exact closed.inter ((closed.preimage hX).inter (isClosed_le hv hh))
    have hcmp : IsCompact S :=
      (show IsCompact strip from isCompact_Icc).of_isClosed_subset hclosed (fun _ h => h.1)
    obtain ⟨z,hz,hle⟩ := hcmp.exists_isMinOn (show S.Nonempty from ⟨t,ht⟩) continuousOn_id
    have hmin : ∀ u ∈ S, z ≤ u := isMinOn_iff.mp hle
    refine ⟨z, ⟨hz,fun u hu h => (hmin u h).not_gt hu⟩, ?_⟩
    intro w hw
    exact le_antisymm (not_lt.mp (fun h => hw.2 z h hz)) (hmin w hw.1)
  · rintro ⟨t,ht,_⟩
    exact ⟨t,ht.1⟩


def changed (y : ℝ) := y ∈ Icc (-1/4:ℝ) (1/4) ∨ y ∈ Icc (5/4:ℝ) (15/8)

theorem fixed (deep other : Bool) (hn : ¬changed y) : height deep x y = height other x y := by
  unfold changed at hn
  simp only [mem_Icc] at hn
  rw [height,height,outside_eq deep other (by grind) (by grind)]

theorem low_strip (deep : Bool) (hx : x ∈ strip) (hy : changed y) :
    height deep x y ≤ 720 - 9*x^2 := by
  have h : spine y = 0 ∧ row deep y ≤ 720 := by
    rcases hy with h|h
    · exact ⟨spine_mid h,mid_bound deep h⟩
    · exact ⟨spine_rear h.1,rear_bound deep h.1 (by linarith [h.2])⟩
  have hm := cross_factor hx (show |(0:ℝ)| ≤ 1 by norm_num)
  have hw : 0 ≤ 1-(x-0)^2/80 := by linarith
  have hk : 0 ≤ 720*(1-(x-0)^2/80) := mul_nonneg (by norm_num) hw
  rw [height,h.1,colHeight]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.2 hw)
    (taper_nonneg x)).trans ?_
  refine (mul_le_of_le_one_left hk (show taper x ≤ 1 from Real.smoothTransition.le_one _)).trans ?_
  linarith

/-- Projection of a changed point onto the near summit row keeps it on
the untapered part. In fact at least six metres of vertical cover remain. -/
theorem covered (hx : x ∈ strip) (hk : k ∈ Icc (2/5:ℝ) (4/5))
    (hE : E ≤ 800) (hz : z ≤ 720-9*x^2) :
    |k*x| ≤ 8/5 ∧ (1-k)*E+k*z + 6 ≤ 800-10*(k*x+1)^2 := by
  have h0 : 0 ≤ k := by linarith [hk.1]
  have h1 : 0 ≤ 1-k := by linarith [hk.2]
  constructor
  · rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_left hx.1 h0,
      mul_le_mul_of_nonneg_left hx.2 h0,hk.2]
  have hn : 0 ≤ 9-10*k := by linarith [hk.2]
  linarith [mul_le_mul_of_nonneg_left hE h1,mul_le_mul_of_nonneg_left hz h0,
    mul_le_mul_of_nonneg_left hx.2 h0,mul_nonneg (mul_nonneg h0 hn) (sq_nonneg x),hk.1]

theorem cover (other : Bool) (hF : F ∈ Icc (3:ℝ) 4) (hE : E ≤ 800)
    {p : ℝ × ℝ} (hh : hits deep F E p y) :
    hits other F E p y ∨ (-1 < y ∧ ∀ d, hits d F E p (-1)) := by
  obtain ⟨hy,hx,hz⟩ := hh
  by_cases hc : changed y
  · right
    have hlow : -1/4 ≤ y := by rcases hc with h|h <;> linarith [h.1]
    have hd : 0 < F+y := by linarith [hF.1]
    let k := (F-1)/(F+y)
    have hk : k ∈ Icc (2/5:ℝ) (4/5) := by
      unfold k
      rw [mem_Icc,le_div_iff₀ hd,div_le_iff₀ hd]
      constructor <;> linarith [hF.1,hF.2,hy.2]
    have hmul : k*(F+y) = F-1 := div_mul_cancel₀ _ hd.ne'
    have he : k*(p.1*(F+y)) = p.1*(F+ -1) := by
      rw [mul_left_comm,hmul,sub_eq_add_neg]
    have hv : (1-k)*E+k*(E+p.2*(F+y)) = E+p.2*(F+ -1) := by
      linarith [congrArg (p.2 * ·) hmul]
    obtain ⟨ha,hb⟩ := covered hx hk hE (hz.trans (low_strip deep hx hc))
    rw [he] at ha
    rw [he,hv] at hb
    refine ⟨by linarith,fun d => ⟨by norm_num [strip],?_,?_⟩⟩
    · have hh := abs_le.mp ha
      constructor <;> linarith [hh.1,hh.2]
    · rw [height,colHeight,taper_full ha,left_spine,first_top]
      linarith
  exact Or.inl ⟨hy,hx,by rw [fixed other deep hc]; exact hz⟩

theorem front_kept (other : Bool) (hF : F ∈ Icc (3:ℝ) 4) (hE : E ≤ 800)
    {p : ℝ × ℝ} (h : front deep F E p y) : front other F E p y := by
  constructor
  · rcases cover other hF hE h.1 with hn|hn
    · exact hn
    · exact (h.2 (-1) hn.1 (hn.2 deep)).elim
  · intro z hz hzh
    rcases cover deep hF hE hzh with hn|hn
    · exact h.2 z hz hn
    · exact h.2 (-1) (hn.1.trans hz) (hn.2 deep)

theorem same_front (hF : F ∈ Icc (3:ℝ) 4) (hE : E ≤ 800)
    (p : ℝ × ℝ) (y : ℝ) : front false F E p y ↔ front true F E p y :=
  ⟨front_kept true hF hE,front_kept false hF hE⟩

theorem same_picture (hF : F ∈ Icc (3:ℝ) 4) (hE : E ≤ 800) :
    picture false F E = picture true F E := by
  ext p
  rw [first_contact,first_contact]
  simp only [same_front hF hE]

/-! At summit level the two highest pixels are occupied by distinct tops. -/

theorem no_higher_pixel (hF : 2 < F) (h : (u,v) ∈ picture deep F 800) : v ≤ 0 := by
  obtain ⟨y,hy,hx,hz⟩ := h
  dsimp at hx hz
  by_contra! hv
  linarith [mul_pos hv (show 0 < F+y by linarith [hy.1]),ceiling deep hx hy]

theorem separate_pixels (hF : 2 < F) : (-1:ℝ)/(F-1) < 1/(F+1) := by
  rw [div_lt_div_iff₀ (show 0 < F-1 by linarith) (show 0 < F+1 by linarith)]
  linarith

theorem level_hits (deep : Bool) (hF : 2 < F) (u t : ℝ) :
    hits deep F 800 (u,0) t ↔
    (u = -1/(F-1) ∧ t = -1) ∨ (u = 1/(F+1) ∧ t = 1) := by
  have hp : F-1 ≠ 0 := by linarith
  have hq : F+1 ≠ 0 := by linarith
  constructor
  · rintro ⟨hy,hx,hz⟩
    simp only [zero_mul,add_zero] at hz
    rcases (highest deep hx hy).mp (le_antisymm (ceiling deep hx hy) hz) with ⟨hx,rfl⟩|⟨hx,rfl⟩
    · exact Or.inl ⟨(eq_div_iff hp).mpr (by dsimp at hx; linarith),rfl⟩
    · exact Or.inr ⟨(eq_div_iff hq).mpr hx,rfl⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · have hx : -1/(F-1)*(F+(-1)) = -1 := by
        rw [← sub_eq_add_neg,div_mul_cancel₀ _ hp]
      simp only [hits, hx, left_peak, zero_mul, add_zero]
      norm_num [strip]
    · have hx : 1/(F+1)*(F+1) = 1 := div_mul_cancel₀ _ hq
      simp only [hits, hx, right_peak, zero_mul, add_zero]
      norm_num [strip]

theorem visible_peaks (deep : Bool) (hF : 2 < F) :
    front deep F 800 (-1/(F-1),0) (-1) ∧
    front deep F 800 (1/(F+1),0) 1 ∧
    ∀ u, (u,0) ∈ picture deep F 800 ↔
        u = -1/(F-1) ∨ u = 1/(F+1) := by
  have hh := level_hits deep hF
  refine ⟨⟨(hh _ _).2 (Or.inl ⟨rfl,rfl⟩),?_⟩,
    ⟨(hh _ _).2 (Or.inr ⟨rfl,rfl⟩),?_⟩,?_⟩
  · intro z hz h
    rcases (hh _ _).1 h with h|h <;> linarith [h.2]
  · intro z hz h
    rcases (hh _ _).1 h with h|h
    · exact (separate_pixels hF).ne h.1.symm
    · linarith [h.2]
  · intro u
    constructor
    · rintro ⟨t,ht⟩
      rcases (hh _ _).1 ht with h|h
      · exact Or.inl h.1
      · exact Or.inr h.1
    · rintro (rfl|rfl)
      · exact ⟨-1,(hh _ _).2 (Or.inl ⟨rfl,rfl⟩)⟩
      · exact ⟨1,(hh _ _).2 (Or.inr ⟨rfl,rfl⟩)⟩

end Paired
