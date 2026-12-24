import MountainPasses.Twin

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient

namespace MountainPasses


namespace Twin


/-! The level band is divided into an inner rectangle, a central portion sliced
vertically, and an outer portion sliced horizontally. No coarea theorem or
regularity of the inverse of the height function is required. -/

theorem volume_width {S : Set ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hs : ∀ a ∈ S, ∀ b ∈ S, |a| ≤ |b| → |b| - |a| ≤ d) :
    volume S ≤ ENNReal.ofReal (4*d) := by
  rcases S.eq_empty_or_nonempty with he|⟨a,ha⟩
  · simp [he]
  have hsub : S ⊆ closedBall |a| d ∪ closedBall (-|a|) d := by
    intro b hb
    have h : abs (|b| - |a|) ≤ d := by
      rcases le_total |a| |b| with hab|hab
      · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
        exact hs a ha b hb hab
      · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hab)]
        exact hs b hb a ha hab
    rcases le_total 0 b with hb'|hb'
    · left
      rwa [abs_of_nonneg hb',← Real.dist_eq,← mem_closedBall] at h
    · right
      rw [mem_closedBall, Real.dist_eq, ← abs_neg, show -(b - -|a|) = -b - |a| by ring]
      rwa [abs_of_nonpos hb'] at h
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [Real.volume_closedBall,Real.volume_closedBall,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith

variable {ω : ℝ → ℝ} (h : Modulus ω) {t a b ε : ℝ}
include h

theorem double_radius (ht : 0 < t) (ht' : t ≤ 1) (hb : b ≤ 1)
    (hle : primitive ω b ≤ 2 * primitive ω t) : b ≤ 2*t := by
  rcases le_total b t with hbt|htb
  · linarith
  apply (mul_le_mul_iff_left₀ (h.pos ht ht')).mp
  linarith [h.increment ht.le htb hb,h.primitive_le ⟨ht.le,ht'⟩]

theorem compare_slope (ht : 0 < t) (ht' : t ≤ 1) (ha : a ∈ Icc (0:ℝ) 1)
    (hle : primitive ω t ≤ 8 * primitive ω a) : ω t ≤ 16 * ω a := by
  have hna : 0 ≤ ω a := ha.1.trans (h.id_le ha)
  rcases le_total t a with hta|hat
  · linarith [h.mono ⟨ht.le,ht'⟩ ha hta]
  apply (mul_le_mul_iff_right₀ ht).mp
  linarith [h.primitive_lower ⟨ht.le,ht'⟩,h.primitive_le ha,
    mul_le_mul_of_nonneg_right hat hna]

theorem vertical_width (ht : 0 < t) (ht' : t ≤ 1) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) (hε : ε ≤ primitive ω t)
    (hu : primitive ω t ≤ 3/16)
    (hA : |q (primitive ω t) - primitive ω a| ≤ ε)
    (hB : |q (primitive ω t) - primitive ω b| ≤ ε) :
    b-a ≤ 32*ε / ω t := by
  apply (le_div_iff₀ (h.pos ht ht')).mpr
  obtain ⟨_,ha'⟩ := abs_le.mp hA
  obtain ⟨hb',_⟩ := abs_le.mp hB
  have hwp := h.pos ht ht'
  by_cases hnear : primitive ω t ≤ 8*ε
  · have hbt := double_radius h ht ht' hb (by linarith [q_le (primitive ω t)])
    have hle := mul_le_mul_of_nonneg_right (show b-a ≤ 2*t by linarith) hwp.le
    linarith [h.primitive_lower ⟨ht.le,ht'⟩]
  · have hw := compare_slope h ht ht' ⟨ha,hab.trans hb⟩
      (by linarith [q_small (h.primitive_pos ht ht').le hu])
    linarith [mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hab),h.increment ha hab hb]

theorem horizontal_width {u : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) (hε : 0 ≤ ε)
    (hu : 3/16 ≤ primitive ω a)
    (hA : |q (primitive ω a) - u| ≤ ε)
    (hB : |q (primitive ω b) - u| ≤ ε) :
    b-a ≤ 32*ε := by
  have ha' : a ∈ Icc (0:ℝ) 1 := ⟨ha,hab.trans hb⟩
  have hab' := h.primitive_strict.monotoneOn ha' ⟨ha.trans hab,hb⟩ hab
  have hl : 3/16 ≤ ω a := hu.trans ((h.primitive_le_id ha').trans (h.id_le ha'))
  have hq : (primitive ω b - primitive ω a)/2 ≤
      q (primitive ω a) - q (primitive ω b) := by
    rw [q_diff]
    nlinarith [mul_nonneg (sub_nonneg.mpr hab')
      (show 0 ≤ 4*(primitive ω a + primitive ω b) - 3/2 by linarith)]
  linarith [(abs_le.mp hA).2,(abs_le.mp hB).1,h.increment ha hab hb,
    mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hab)]

def innerBox (ρ : ℝ) := Icc (-ρ) ρ ×ˢ Icc (-(2*ρ)) (2*ρ)

def central (ω : ℝ → ℝ) (ρ ε : ℝ) := {p : ℝ × ℝ |
    ρ < |p.1| ∧ |p.1| ≤ 1 ∧ |p.2| ≤ 1 ∧ evenU ω p.1 ≤ 3/16 ∧
      |q (evenU ω p.1) - evenU ω p.2| ≤ ε}

def outer (ω : ℝ → ℝ) (ε : ℝ) := {p : ℝ × ℝ |
    |p.1| ≤ 1 ∧ |p.2| ≤ 1 ∧ 3/16 ≤ evenU ω p.1 ∧
      |q (evenU ω p.1) - evenU ω p.2| ≤ ε}

variable {ρ : ℝ}

theorem cover (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (he : primitive ω ρ = ε) :
    band (terrain ω) 0 ε ⊆ Complex.measurableEquivRealProd ⁻¹'
      ((innerBox ρ ∪ central ω ρ ε) ∪ outer ω ε) := by
  intro z hz
  obtain ⟨hx,hy⟩ := coords hz.1
  have hband : |q (evenU ω z.re) - evenU ω z.im| ≤ ε := by
    have hb : dist (terrain ω z) 0 < ε := hz.2
    simpa [Real.dist_eq,terrain] using hb.le
  rcases le_total (3/16) (evenU ω z.re) with hlo|hhi
  · exact Or.inr ⟨hx,hy,hlo,hband⟩
  left
  rcases lt_or_ge ρ |z.re| with hx'|hx'
  · exact Or.inr ⟨hx',hx,hy,hhi,hband⟩
  have hle : primitive ω |z.im| ≤ 2 * primitive ω ρ := by
    have ht := h.primitive_strict.monotoneOn ⟨abs_nonneg _,hx⟩ ⟨hρ.le,hρ'⟩ hx'
    rw [← h.even_eq hx] at ht
    rw [← h.even_eq hy]
    linarith [q_le (evenU ω z.re), (abs_le.mp hband).1]
  exact Or.inl ⟨abs_le.mp hx',abs_le.mp (double_radius h hρ hρ' hy hle)⟩

theorem bandClosed {ε : ℝ} :
    IsClosed {p : ℝ × ℝ | |q (evenU ω p.1) - evenU ω p.2| ≤ ε} := by
  have hq : Continuous q := continuous_id.sub (continuous_const.mul (continuous_id.pow 2))
  exact isClosed_le (((hq.comp (h.even_c1.continuous.comp continuous_fst)).sub
    (h.even_c1.continuous.comp continuous_snd)).abs) continuous_const

theorem measurable_central : MeasurableSet (central ω ρ ε) :=
  (isOpen_lt continuous_const continuous_fst.abs).measurableSet.inter
    ((isClosed_le continuous_fst.abs continuous_const).measurableSet.inter
      ((isClosed_le continuous_snd.abs continuous_const).measurableSet.inter
        ((isClosed_le (h.even_c1.continuous.comp continuous_fst) continuous_const).measurableSet.inter
          (bandClosed h).measurableSet)))

theorem measurable_outer : MeasurableSet (outer ω ε) :=
  (isClosed_le continuous_fst.abs continuous_const).measurableSet.inter
    ((isClosed_le continuous_snd.abs continuous_const).measurableSet.inter
      ((isClosed_le continuous_const (h.even_c1.continuous.comp continuous_fst)).measurableSet.inter
        (bandClosed h).measurableSet))

theorem central_slice {x : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (he : primitive ω ρ = ε) (hx : |x| ∈ Ioc ρ 1) :
    volume (Prod.mk x ⁻¹' central ω ρ ε) ≤ ENNReal.ofReal (128*ε) * reciprocal ω |x| := by
  have ht := hρ.trans hx.1
  have hε := (h.primitive_pos hρ hρ').trans_eq he
  have hw := h.pos ht hx.2
  rw [reciprocal,← ENNReal.ofReal_mul (by positivity),
    show 128*ε * (1/ω |x|) = 4 * (32*ε / ω |x|) by ring]
  apply volume_width (by positivity)
  intro a ha b hb hab
  have ha' : (x,a) ∈ central ω ρ ε := ha
  have hb' : (x,b) ∈ central ω ρ ε := hb
  obtain ⟨_,_,hA,hu,hqa⟩ := ha'
  obtain ⟨_,_,hB,_,hqb⟩ := hb'
  dsimp at hA hu hqa hB hqb
  rw [h.even_eq hx.2] at hu hqa hqb
  rw [h.even_eq hA] at hqa
  rw [h.even_eq hB] at hqb
  exact vertical_width h ht hx.2 (abs_nonneg a) hab hB
    (he ▸ h.primitive_strict.monotoneOn ⟨hρ.le,hρ'⟩ ⟨ht.le,hx.2⟩ hx.1.le) hu hqa hqb

theorem outer_slice (hε : 0 < ε) (y : ℝ) :
    volume ((fun x => (x,y)) ⁻¹' outer ω ε) ≤ ENNReal.ofReal (128*ε) := by
  rw [show 128*ε = 4 * (32*ε) by ring]
  apply volume_width (by positivity)
  intro a ha b hb hab
  have ha' : (a,y) ∈ outer ω ε := ha
  have hb' : (b,y) ∈ outer ω ε := hb
  obtain ⟨hA,_,hu,hqa⟩ := ha'
  obtain ⟨hB,_,_,hqb⟩ := hb'
  dsimp at hA hu hqa hB hqb
  rw [h.even_eq hA] at hu hqa
  rw [h.even_eq hB] at hqb
  exact horizontal_width h (abs_nonneg a) hab hB hε.le hu hqa hqb

end Twin
end MountainPasses
