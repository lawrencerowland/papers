import Paired.Observation
/-! A shift of the two flanks by equal amounts at equal radii.
It changes the location of the feet and fixes the vicinity of the summit. -/
noncomputable section
open Set Filter Topology Real MeasureTheory
open scoped ContDiff ENNReal
namespace Paired.Slide

def D (u : ℝ) := smoothTransition (8*((u-1)^2-1/8))
def shift (t u : ℝ) := u - 2*t*D u
def undo (t : ℝ) := Function.invFun (shift t)

variable {u y t r : ℝ}

theorem D_smooth : ContDiff ℝ ∞ D := by
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  unfold D
  fun_prop

theorem stays (t : ℝ) (h : |u-1| ≤ 1/3) : shift t u = u := by
  have hh := abs_le.mp h
  have hz : D u = 0 := smoothTransition.zero_of_nonpos (by nlinarith [hh.1,hh.2])
  simp [shift,hz]

theorem moves (t : ℝ) (h : 1/2 ≤ |u-1|) : shift t u = u-2*t := by
  have hz : D u = 1 := smoothTransition.one_of_one_le (by
    nlinarith [sq_abs (u-1)])
  simp [shift,hz]

theorem shift_smooth (t : ℝ) : ContDiff ℝ ∞ (shift t) :=
  contDiff_id.sub (contDiff_const.mul D_smooth)

def Good (t : ℝ) := ∀ u, 0 < deriv (shift t) u

theorem small : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc (0:ℝ) δ, Good t := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 2) (D_smooth.continuous_deriv (by simp)).continuousOn
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by norm_num))
  have hd : 0 < 4*(C+1) := by positivity
  refine ⟨1/(4*(C+1)),by positivity,?_⟩
  intro t ht u
  by_cases hu : u ∈ Icc (0:ℝ) 2
  · have hh := ((hasDerivAt_id' u).sub (((D_smooth.differentiable
      (by simp)) u).hasDerivAt.const_mul (2*t))).deriv
    change deriv (shift t) u = _ at hh
    rw [hh]
    have hm : deriv D u ≤ C := (le_abs_self _).trans (by simpa using hC _ hu)
    linarith [(le_div_iff₀ hd).mp ht.2,mul_le_mul_of_nonneg_left hm ht.1,ht.1]
  have he : shift t =ᶠ[𝓝 u] (fun y => y - 2*t) := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds
      (show u ∈ (Icc (0:ℝ) 2)ᶜ from hu)] with y hy
    apply moves
    by_contra! hn
    exact hy ⟨by linarith [(abs_lt.mp hn).1],by linarith [(abs_lt.mp hn).2]⟩
  rw [he.deriv_eq,((hasDerivAt_id' u).sub_const _).deriv]
  norm_num

theorem mono (ht : Good t) : StrictMono (shift t) := strictMono_of_deriv_pos ht

theorem onto (t : ℝ) : Function.Surjective (shift t) := by
  intro y
  obtain ⟨x,_,he⟩ := intermediate_value_Icc
    (show min 0 (y+2*t) ≤ max 2 (y+2*t) from
      (min_le_right ..).trans (le_max_right ..)) (shift_smooth t).continuous.continuousOn
    (show y ∈ Icc (shift t (min 0 (y+2*t))) (shift t (max 2 (y+2*t))) by
      rw [moves t (u := min 0 (y+2*t)) (by linarith [neg_le_abs (min 0 (y+2*t)-1), min_le_left (0:ℝ) (y+2*t)]),moves t (u := max 2 (y+2*t))
        (by linarith [le_abs_self (max 2 (y+2*t)-1),le_max_left (2:ℝ) (y+2*t)])]
      constructor
      · linarith [min_le_right (0:ℝ) (y+2*t)]
      linarith [le_max_right (2:ℝ) (y+2*t)])
  exact ⟨x,he⟩

theorem inv (ht : Good t) (u : ℝ) : undo t (shift t u) = u :=
  Function.leftInverse_invFun (mono ht).injective u
theorem inv' (t y : ℝ) : shift t (undo t y) = y := Function.rightInverse_invFun (onto t) y

theorem undo_smooth (ht : Good t) : ContDiff ℝ ∞ (undo t) := by
  let e := ((mono ht).orderIsoOfSurjective _ (onto t)).toHomeomorph
  have he : undo t = e.symm := by
    funext y
    exact (mono ht).injective ((inv' t y).trans (e.apply_symm_apply y).symm)
  rw [he]
  exact e.contDiff_symm_deriv (fun u => (ht u).ne')
    (fun u => ((shift_smooth t).differentiable (by simp) u).hasDerivAt) (shift_smooth t)

theorem undo_pos (ht : Good t) (y : ℝ) : 0 < deriv (undo t) y := by
  have h := HasDerivAt.of_local_left_inverse (g := undo t) (a := y)
    (undo_smooth ht).continuous.continuousAt
    ((shift_smooth t).differentiable (by simp) _).hasDerivAt (ht _).ne'
    (Eventually.of_forall (inv' t))
  rw [h.deriv]
  exact inv_pos.mpr (ht _)

theorem undo_mono (ht : Good t) : StrictMono (undo t) := strictMono_of_deriv_pos (undo_pos ht)

theorem unchanged (ht : Good t) (h : |y-1| ≤ 1/3) : undo t y = y :=
  (mono ht).injective ((inv' t y).trans (stays t h).symm)

def left (t : ℝ) := 1/4-2*t
def right (t : ℝ) := 7/4-2*t

theorem left_eq (ht : Good t) : undo t (left t) = 1/4 :=
  (mono ht).injective ((inv' _ _).trans (moves t (by norm_num)).symm)
theorem right_eq (ht : Good t) : undo t (right t) = 7/4 :=
  (mono ht).injective ((inv' _ _).trans (moves t (by norm_num)).symm)
theorem top_eq (ht : Good t) : undo t 1 = 1 := unchanged ht (by norm_num)

end Paired.Slide
