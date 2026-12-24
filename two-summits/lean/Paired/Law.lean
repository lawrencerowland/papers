import Paired.Pieces
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! An exact equality of conditional height laws at every x, and thus of
the joint and marginal laws. No sampling or area formula for singular maps. -/
noncomputable section
open Filter MeasureTheory Set TwoSummits
open scoped ENNReal
namespace Paired

def mass (f : ℝ → ℝ) (s : Set ℝ) (a b : ℝ) : ℝ≥0∞ :=
  volume (Icc a b ∩ f ⁻¹' s)

variable {g f : ℝ → ℝ} {a b c x l h : ℝ} {s : Set ℝ}

theorem mass_congr (he : EqOn f g (Icc a b)) (s : Set ℝ) : mass f s a b = mass g s a b := by
  unfold mass
  congr 1
  ext y
  simp only [mem_inter_iff,mem_preimage]
  exact and_congr_right fun hy => by rw [he hy]

theorem mass_ioc (f : ℝ → ℝ) (s : Set ℝ) (a b : ℝ) :
    mass f s a b = volume (Ioc a b ∩ f ⁻¹' s) :=
  measure_congr (Ioc_ae_eq_Icc.symm.inter EventuallyEq.rfl)

theorem mass_split (hf : Continuous f) (hs : MeasurableSet s) (hab : a ≤ b) (hbc : b ≤ c) :
    mass f s a c = mass f s a b + mass f s b c := by
  rw [mass_ioc,mass_ioc f s a b,mass_ioc f s b c,
    ← Ioc_union_Ioc_eq_Ioc hab hbc,union_inter_distrib_right]
  apply measure_union _ (measurableSet_Ioc.inter (hf.measurable hs))
  exact Disjoint.mono inter_subset_left inter_subset_left
    (Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _)))

/-- A rescaling, including the option to read the interval backwards. -/
theorem rescale (f : ℝ → ℝ) (s : Set ℝ) {p d : ℝ} (hd : d ≠ 0)
    (hi : ∀ y, y ∈ Icc a b ↔ (y-p)/d ∈ Icc (0:ℝ) 1) :
    mass (fun y => f ((y-p)/d)) s a b = ENNReal.ofReal |d| * mass f s 0 1 := by
  let S := Icc (0:ℝ) 1 ∩ f ⁻¹' s
  have he : Icc a b ∩ (fun y => f ((y-p)/d)) ⁻¹' s =
      (fun y => y + -p) ⁻¹' ((fun t => d⁻¹*t) ⁻¹' S) := by
    ext y
    simp only [S,mem_inter_iff,mem_preimage,hi y,div_eq_inv_mul,sub_eq_add_neg]
  unfold mass
  rw [he,measure_preimage_add_right,Real.volume_preimage_mul_left (inv_ne_zero hd),
    inv_inv]

theorem rescale_fwd (f : ℝ → ℝ) (s : Set ℝ) (hab : a < b) :
    mass (fun y => f ((y-a)/(b-a))) s a b =
    ENNReal.ofReal (b-a) * mass f s 0 1 := by
  have hd := sub_pos.mpr hab
  rw [rescale f s hd.ne',abs_of_pos hd]
  intro y
  rw [mem_Icc,mem_Icc,le_div_iff₀ hd, div_le_iff₀ hd]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem rescale_rev (f : ℝ → ℝ) (s : Set ℝ) (hab : a < b) :
    mass (fun y => f ((y-b)/(a-b))) s a b =
    ENNReal.ofReal (b-a) * mass f s 0 1 := by
  have hd := sub_neg.mpr hab
  rw [rescale f s hd.ne,abs_of_neg hd,neg_sub]
  intro y
  rw [mem_Icc,mem_Icc,le_div_iff_of_neg hd, div_le_iff_of_neg hd]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

/-- Unit-length contribution from any of the changing ramps. -/
def unitMass (x : ℝ) (s : Set ℝ) (l h : ℝ) :=
  mass (fun t => colHeight x 0 (l+(h-l)*Real.smoothTransition t)) s 0 1

variable {deep : Bool}

theorem contribution (x : ℝ) (s : Set ℝ)
    (hrow : EqOn (segment a b l h) (row deep) (Icc a b))
    (hab : a < b) (hp : ∀ y ∈ Icc a b, spine y = 0) :
    mass (height deep x) s a b = ENNReal.ofReal (b-a) * unitMass x s l h := by
  unfold unitMass
  rw [← rescale_fwd _ _ hab]
  apply mass_congr
  intro y hy
  rw [height,hp y hy,← hrow hy]
  rfl

theorem contribution_rev (x : ℝ) (s : Set ℝ)
    (hrow : EqOn (segment a b h l) (row deep) (Icc a b))
    (hab : a < b) (hp : ∀ y ∈ Icc a b, spine y = 0) :
    mass (height deep x) s a b = ENNReal.ofReal (b-a) * unitMass x s l h := by
  unfold unitMass
  rw [← rescale_rev _ _ hab]
  apply mass_congr
  intro y hy
  rw [height,hp y hy,← hrow hy]
  change colHeight x 0 (h+(l-h)*Real.smoothTransition ((y-a)/(b-a))) =
    colHeight x 0 (l+(h-l)*Real.smoothTransition ((y-b)/(a-b)))
  have he : (y-b)/(a-b) = 1-(y-a)/(b-a) := by
    have h₁ := (sub_pos.mpr hab).ne'
    have h₂ := (sub_neg.mpr hab).ne
    field_simp
    ring
  rw [he,step_flip]
  congr 1
  ring

theorem mass_middle (x : ℝ) (s : Set ℝ) (hs : MeasurableSet s) :
    mass (height false x) s (-1/4) (1/4) + mass (height false x) s (5/4) (15/8) =
    mass (height true x) s (-1/4) (1/4) + mass (height true x) s (5/4) (15/8) := by
  rw [mass_split (a := -1/4) (b := 0) (c := 1/4)
      (height_continuous false x) hs (by norm_num) (by norm_num),
      mass_split (a := 5/4) (b := 11/8) (c := 15/8)
      (height_continuous false x) hs (by norm_num) (by norm_num),
      mass_split (a := -1/4) (b := 0) (c := 1/4)
      (height_continuous true x) hs (by norm_num) (by norm_num),
      mass_split (a := -1/4) (b := -1/8) (c := 0)
      (height_continuous true x) hs (by norm_num) (by norm_num),
      mass_split (a := 0) (b := 1/8) (c := 1/4)
      (height_continuous true x) hs (by norm_num) (by norm_num),
      mass_split (a := 5/4) (b := 13/8) (c := 15/8)
      (height_continuous true x) hs (by norm_num) (by norm_num)]
  rw [
    contribution_rev x s part_A₁ (by norm_num)
      (fun _ ⟨ha,hb⟩ => spine_mid ⟨by linarith,by linarith⟩),
    contribution x s part_A₂ (by norm_num)
      (fun _ ⟨ha,hb⟩ => spine_mid ⟨by linarith,by linarith⟩),
    contribution_rev x s part_A₃ (by norm_num)
      (fun _ ⟨ha,hb⟩ => spine_rear (by linarith)),
    contribution_rev x s part_A₄ (by norm_num)
      (fun _ ⟨ha,hb⟩ => spine_rear (by linarith)),
    contribution_rev x s part_B₁ (by norm_num)
      (fun _ ⟨ha,hb⟩ => spine_mid ⟨by linarith,by linarith⟩),
    contribution_rev x s part_B₂ (by norm_num)
      (fun _ ⟨ha,hb⟩ => spine_mid ⟨by linarith,by linarith⟩),
    contribution x s part_B₃ (by norm_num)
      (fun _ ⟨ha,hb⟩ => spine_mid ⟨by linarith,by linarith⟩),
    contribution x s part_B₄ (by norm_num)
      (fun _ ⟨ha,hb⟩ => spine_mid ⟨by linarith,by linarith⟩),
    contribution_rev x s part_B₅ (by norm_num)
      (fun _ ⟨ha,hb⟩ => spine_rear (by linarith)),
    contribution_rev x s part_B₆ (by norm_num)
      (fun _ ⟨ha,hb⟩ => spine_rear (by linarith))]
  let q := ENNReal.ofReal (1/8)
  have h₂ : ENNReal.ofReal (1/4) = 2*q := by
    rw [show (1:ℝ)/4 = 1/8 + 1/8 by norm_num, ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact (two_mul q).symm
  have h₃ : ENNReal.ofReal (3/8) = 3*q := by
    rw [show (3:ℝ)/8 = 1/4 + 1/8 by norm_num, ENNReal.ofReal_add (by norm_num) (by norm_num), h₂]
    change 2*q + q = 3*q
    ring
  have h₄ : ENNReal.ofReal (1/2) = 4*q := by
    rw [show (1:ℝ)/2 = 1/4 + 1/4 by norm_num, ENNReal.ofReal_add (by norm_num) (by norm_num), h₂]
    ring
  norm_num only [sub_zero,zero_sub,neg_neg] at *
  rw [h₂,h₃,h₄]
  dsimp [q]
  ring

/-- For every fixed x the lengths coincide for every Borel set of heights. -/
theorem conditional_law (x : ℝ) (s : Set ℝ) (hs : MeasurableSet s) :
    mass (height false x) s (-2) 2 = mass (height true x) s (-2) 2 := by
  have eq (a b : ℝ) (h₁ : b ≤ -1/4 ∨ 1/4 ≤ a) (h₂ : b ≤ 5/4 ∨ 15/8 ≤ a) :
      mass (height false x) s a b = mass (height true x) s a b := by
    apply mass_congr
    rintro y ⟨ha,hb⟩
    rw [height,height,outside_eq false true (by grind) (by grind)]
  have split (d : Bool) :
      mass (height d x) s (-2) 2 =
        mass (height d x) s (-2) (-1/4) + mass (height d x) s (1/4) (5/4) +
        mass (height d x) s (15/8) 2 +
        (mass (height d x) s (-1/4) (1/4) + mass (height d x) s (5/4) (15/8)) := by
    rw [mass_split (a := -2) (b := -1/4) (c := 2)
      (height_continuous d x) hs (by norm_num) (by norm_num),
      mass_split (a := -1/4) (b := 1/4) (c := 2)
      (height_continuous d x) hs (by norm_num) (by norm_num),
      mass_split (a := 1/4) (b := 5/4) (c := 2)
      (height_continuous d x) hs (by norm_num) (by norm_num),
      mass_split (a := 5/4) (b := 15/8) (c := 2)
      (height_continuous d x) hs (by norm_num) (by norm_num)]
    ring
  rw [split false,split true,mass_middle x s hs,
    eq (-2) (-1/4) (by norm_num) (by norm_num),
    eq (1/4) (5/4) (by norm_num) (by norm_num),
    eq (15/8) 2 (by norm_num) (by norm_num)]

def ground : Measure (ℝ × ℝ) := volume.restrict (strip ×ˢ strip)
def observe (deep : Bool) (p : ℝ × ℝ) := (p.1,height deep p.1 p.2)

theorem observe_measurable (deep : Bool) : Measurable (observe deep) :=
  measurable_fst.prodMk (smooth deep).continuous.measurable

theorem joint_law : Measure.map (observe false) ground = Measure.map (observe true) ground := by
  have sq : MeasurableSet (strip ×ˢ strip) := measurableSet_Icc.prod measurableSet_Icc
  ext s hs
  have he (d : Bool) := observe_measurable d hs
  unfold ground
  rw [Measure.map_apply (observe_measurable false) hs,Measure.map_apply (observe_measurable true) hs,
    Measure.restrict_apply (he false),Measure.restrict_apply (he true),
    Measure.volume_eq_prod,Measure.prod_apply ((he false).inter sq),
    Measure.prod_apply ((he true).inter sq)]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ strip
  · have heq (d : Bool) :
        Prod.mk x ⁻¹' (observe d ⁻¹' s ∩ strip ×ˢ strip) =
        strip ∩ height d x ⁻¹' (Prod.mk x ⁻¹' s) := by
      ext y
      simp [observe,hx,and_comm]
    rw [heq false,heq true]
    exact conditional_law x _ ((measurable_const.prodMk measurable_id) hs)
  · have hn (d : Bool) : Prod.mk x ⁻¹' (observe d ⁻¹' s ∩ strip ×ˢ strip) = ∅ := by
      ext y
      simp [hx]
    rw [hn false,hn true]

/-- Pushforward of ordinary area agrees, with no restriction on bin size. -/
theorem height_law :
    Measure.map (Function.uncurry (height false)) ground =
    Measure.map (Function.uncurry (height true)) ground := by
  have h := congrArg (Measure.map (Prod.snd : ℝ × ℝ → ℝ)) joint_law
  rw [Measure.map_map measurable_snd (observe_measurable false),
    Measure.map_map measurable_snd (observe_measurable true)] at h
  exact h

end Paired
