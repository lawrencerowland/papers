import Paired.Speed
/-! A diffeomorphism of the entire plane maps the square and its
interior onto themselves. It carries the marked summits to P and Q. -/
noncomputable section
open Set Real Filter Topology TwoSummits
open scoped ContDiff
namespace Paired.Third
open Sard

theorem move_inj : Function.Injective move := by
  rintro ⟨x,y⟩ ⟨u,v⟩ he
  have hx : x = u := congrArg Prod.fst he
  subst u
  have hy : y = v := (Y_mono x).injective (congrArg Prod.snd he)
  rw [hy]

theorem move_surj : Function.Surjective move := by
  rintro ⟨x,y⟩
  obtain ⟨u,hu⟩ := Y_onto x y
  exact ⟨(x,u),Prod.ext rfl hu⟩

def restore := Function.invFun move
theorem move_restore : Function.RightInverse restore move := Function.rightInverse_invFun move_surj
theorem restore_move : Function.LeftInverse restore move := Function.leftInverse_invFun move_inj

theorem move_deriv (z : Plane) : Function.Injective (fderiv ℝ move z) := by
  have hd := (move_smooth.differentiable (by simp) z).hasFDerivAt
  have h₁ := hd.fst.unique (hasFDerivAt_fst (𝕜 := ℝ))
  have h₂ : fderiv ℝ move z (0,1) = (0,deriv (Y z.1) z.2) := by
    have ha := (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)
    have hb := (hasDerivAt_const z.2 z.1).prodMk
      (((Y_smooth z.1).differentiable (by simp) z.2).hasDerivAt)
    have hh : HasFDerivAt move (fderiv ℝ move z) ((fun t => (z.1,t)) z.2) := hd
    exact (hh.comp_hasDerivAt z.2 ha).unique hb
  intro v w he
  have h : fderiv ℝ move z (v-w) = 0 := by rw [map_sub,he,sub_self]
  have hz : (v-w).1 = 0 := by
    have hh := DFunLike.congr_fun h₁ (v-w)
    change (fderiv ℝ move z (v-w)).1 = (v-w).1 at hh
    rw [h] at hh
    exact hh.symm
  have hv : v-w = (v-w).2 • ((0,1) : Plane) := by
    ext <;> simp [hz]
  apply sub_eq_zero.mp
  calc
    v-w = (v-w).2 • ((0,1) : Plane) := hv
    _ = 0 := by
      have hh : fderiv ℝ move z ((v-w).2 • ((0,1) : Plane)) = 0 := hv ▸ h
      rw [map_smul,h₂] at hh
      have ht : (v-w).2 * deriv (Y z.1) z.2 = 0 := congrArg Prod.snd hh
      rw [(mul_eq_zero.mp ht).resolve_right (Y_speed _ _).ne',zero_smul]

theorem restore_smooth : ContDiff ℝ ∞ restore := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  obtain ⟨z,rfl⟩ := move_surj y
  let A := (LinearEquiv.ofInjectiveEndo (fderiv ℝ move z).toLinearMap
    (move_deriv z)).toContinuousLinearEquiv
  have hd : HasFDerivAt move (A : Plane →L[ℝ] Plane) z :=
    (move_smooth.differentiable (by simp) z).hasFDerivAt
  have hc := move_smooth.contDiffAt (x := z)
  have hn : 1 ≤ (∞ : WithTop ℕ∞) := by simp
  apply (hc.to_localInverse hd hn).congr_of_eventuallyEq
  filter_upwards [(hc.hasStrictFDerivAt' hd hn).eventually_right_inverse] with t ht
  exact move_inj ((move_restore t).trans ht.symm)

theorem strip_iff (x y : ℝ) : Y x y ∈ strip ↔ y ∈ strip := by
  rw [strip,mem_Icc,mem_Icc,← (Y_mono x).le_iff_le (a := -2) (b := y),
    ← (Y_mono x).le_iff_le (a := y) (b := 2),edge x (Or.inl le_rfl),edge x (Or.inr le_rfl)]

theorem frame_iff (z : Plane) : move z ∈ frame ↔ z ∈ frame := by
  rw [← square_eq]
  exact and_congr Iff.rfl (strip_iff _ _)

theorem inner_iff (z : Plane) : move z ∈ Sard.inner ↔ z ∈ Sard.inner := by
  change (_ ∧ Y z.1 z.2 ∈ Ioo (-2:ℝ) 2) ↔ (_ ∧ z.2 ∈ Ioo (-2:ℝ) 2)
  refine and_congr Iff.rfl ?_
  rw [mem_Ioo,mem_Ioo,← (Y_mono z.1).lt_iff_lt (a := -2) (b := z.2),
    ← (Y_mono z.1).lt_iff_lt (a := z.2) (b := 2),edge z.1 (Or.inl le_rfl),
    edge z.1 (Or.inr le_rfl)]

theorem move_near : move (-1,-1) = (-1,-1) :=
  Prod.ext rfl (off (by norm_num [active] : (-1:ℝ) ∉ active) _)
theorem move_far : move (1,1/2) = (1,1) := by
  refine Prod.ext rfl ?_
  change Y 1 (1/2) = 1
  rw [Y,plateau (by norm_num [active]) (by norm_num)]
  norm_num [χ]

def place : raw.Placement where
  forward := move
  back := restore
  fc := move_smooth.continuous
  bc := restore_smooth.continuous
  inv := fun z _ => restore_move z
  inv' := fun z _ => move_restore z
  into := fun z hz => (frame_iff z).mpr hz
  onto := fun z hz => (frame_iff _).mp (by rw [move_restore z];exact hz)
  core := fun z _ => by rw [← inner_iff (restore z),move_restore z]
  near := move_near
  far := move_far
  regular := raw.smooth.comp restore_smooth

def third := raw.placed place

theorem third_at (x y : ℝ) : third (x,Y x y) = raw.hill (x,y) :=
  congrArg raw.hill (restore_move (x,y))
theorem third_ok : Admissible third := raw.admissible place
theorem third_pass : bestPass third = 720 := (raw.pass place).trans raw_pass
theorem third_budget : Budgets third 720 := by rw [← raw_pass];exact raw.descent place
end Paired.Third
