import Missing.Source

/-! A cut with nonzero slope on its initial part. The leftover clock
is increasing even at the corner. -/

noncomputable section
open Filter MeasureTheory Set Topology Real Paired
open scoped ContDiff

namespace Missing

theorem read_smooth {F H G : ℝ → ℝ} {u : ℝ}
    (hf : ContDiffAt ℝ ∞ F u) (hd : deriv F u ≠ 0)
    (hh : ContDiffAt ℝ ∞ H u) (he : ∀ᶠ x in 𝓝 u, G (F x) = H x) :
    ContDiffAt ℝ ∞ G (F u) := by
  have hn : 1 ≤ (∞ : WithTop ℕ∞) := by simp
  have ha := (hf.differentiableAt hn).hasDerivAt.hasFDerivAt_equiv hd
  have hb := hf.to_localInverse ha hn
  have hc := (hf.hasStrictFDerivAt' ha hn)
  have hi := hc.localInverse_apply_image
  have ht : Tendsto (hf.localInverse ha hn) (𝓝 (F u)) (𝓝 u) := by
    have hu := hb.continuousAt.tendsto
    rw [show hf.localInverse ha hn (F u) = u from hi] at hu
    exact hu
  have hp : ContDiffAt ℝ ∞ H (hf.localInverse ha hn (F u)) := by
    rwa [show hf.localInverse ha hn (F u) = u from hi]
  apply (hp.comp (F u) hb).congr_of_eventuallyEq
  filter_upwards [hc.eventually_right_inverse,ht.eventually he] with w hw hw'
  change F (hf.localInverse ha hn w) = w at hw
  change G (F (hf.localInverse ha hn w)) = H (hf.localInverse ha hn w) at hw'
  rwa [hw] at hw'

theorem read_speed {F H G : ℝ → ℝ} {u : ℝ}
    (hf : DifferentiableAt ℝ F u) (hg : DifferentiableAt ℝ G (F u))
    (he : ∀ᶠ x in 𝓝 u, G (F x) = H x) (hd : deriv H u ≠ 0) :
    deriv G (F u) ≠ 0 := by
  intro hz
  have hh : G ∘ F =ᶠ[𝓝 u] H := he
  rw [← hh.deriv_eq,deriv_comp u hg hf,hz,zero_mul] at hd
  exact hd rfl

namespace Cut
variable {E : Set ℝ} {P : Plan E} (W : Cut P) {u v w : ℝ}

def t (u : ℝ) := P.k * (P.h u + smoothTransition (u-W.p))
def τ := W.t W.r
def z := P.h W.r
def spare (u : ℝ) := u - W.t u
def vtime (u : ℝ) := u - W.t (min u W.r)
def d := 1/2 - W.τ

theorem zpos : 0 < W.z := P.toSource.pos W.hr.1 W.hr.2
theorem zle : W.z ≤ 1 := (P.toSource.range _).2

theorem t_smooth : ContDiff ℝ ∞ W.t := by
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  exact contDiff_const.mul (P.smooth.add (hs.comp (contDiff_id.sub contDiff_const)))

theorem t_mono : Monotone W.t := fun _ _ huv =>
  mul_le_mul_of_nonneg_left (add_le_add (P.mono huv)
    (smoothTransition.monotone (sub_le_sub_right huv _))) P.kpos.le

theorem t_strict : StrictMonoOn W.t (Icc 0 (1/2)) := fun _ hu _ hv huv =>
  mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le (P.strict hu hv huv)
    (smoothTransition.monotone (sub_le_sub_right huv.le _))) P.kpos

theorem t_initial (hu : u ≤ W.p) : W.t u = P.k * P.h u := by
  rw [t,smoothTransition.zero_of_nonpos (sub_nonpos.mpr hu),add_zero]

theorem t_zero : W.t 0 = 0 := by rw [W.t_initial W.hp.1.le,P.start _ le_rfl,mul_zero]
theorem t_range (u : ℝ) : W.t u ∈ Icc 0 (2*P.k) := by
  have hn := (P.toSource.range u).1
  have hp := smoothTransition.nonneg (u-W.p)
  unfold t
  refine ⟨mul_nonneg P.kpos.le (add_nonneg hn hp),?_⟩
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by linarith [(P.toSource.range u).2,hp,smoothTransition.le_one (u-W.p)]) P.kpos.le

theorem t_deriv (u : ℝ) : deriv W.t u =
    P.k * (deriv P.h u + deriv smoothTransition (u-W.p)) := by
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have hd := ((hs.differentiable (by simp) (u-W.p)).hasDerivAt.comp u
    ((hasDerivAt_id' u).sub_const W.p))
  have he := (((P.smooth.differentiable (by simp) u).hasDerivAt.add hd).const_mul P.k).deriv
  rw [mul_one] at he
  exact he

theorem t_speed (hu : W.p ≤ u) (hu' : u ≤ W.r) : 0 < deriv W.t u := by
  rw [W.t_deriv]
  apply mul_pos P.kpos
  rcases hu.eq_or_lt with h|h
  · rw [← h]
    exact add_pos_of_pos_of_nonneg W.speed smoothTransition.monotone.deriv_nonneg
  exact add_pos_of_nonneg_of_pos P.mono.deriv_nonneg
    (step_speed ⟨sub_pos.mpr h, by linarith [W.hp.1,W.hr.2]⟩)

theorem τpos : 0 < W.τ :=
  W.t_zero.symm.trans_lt (W.t_strict (by norm_num)
    ⟨W.hr.1.le,W.hr.2⟩ W.hr.1)

theorem τle : W.τ ≤ 2*P.k := (W.t_range _).2
theorem dpos : 0 < W.d := by unfold d; linarith [W.τle,P.ksmall]

theorem spare_smooth : ContDiff ℝ ∞ W.spare := contDiff_id.sub W.t_smooth

theorem spare_speed (u : ℝ) : 0 < deriv W.spare u := by
  have hh := mul_le_mul_of_nonneg_left
    (add_le_add (P.dh u) (P.ds (u-W.p))) P.kpos.le
  rw [mul_add P.k P.L, P.kL] at hh
  have he := ((hasDerivAt_id' u).sub
    ((W.t_smooth.differentiable (by simp) u).hasDerivAt)).deriv
  rw [show deriv W.spare u = _ from he, W.t_deriv]
  linarith

theorem spare_strict : StrictMono W.spare := strictMono_of_deriv_pos W.spare_speed

theorem spare_onto : Function.Surjective W.spare := by
  intro y
  obtain ⟨u,_,he⟩ := intermediate_value_Icc
    (show y ≤ y+2*P.k by linarith [P.kpos]) W.spare_smooth.continuous.continuousOn
    (show y ∈ Icc (W.spare y) (W.spare (y+2*P.k)) from by
      unfold spare
      exact ⟨sub_le_self _ (W.t_range _).1,by linarith [(W.t_range (y+2*P.k)).2]⟩)
  exact ⟨u,he⟩

theorem v_before (hu : u ≤ W.r) : W.vtime u = W.spare u := by
  rw [vtime,min_eq_left hu,spare]
theorem v_after (hu : W.r ≤ u) : W.vtime u = u-W.τ := by
  rw [vtime,min_eq_right hu,τ]
theorem v_zero : W.vtime 0 = 0 := by rw [W.v_before W.hr.1.le,spare,W.t_zero,sub_zero]
theorem v_half : W.vtime (1/2) = W.d := W.v_after W.hr.2

theorem v_strict : StrictMono W.vtime := by
  intro u v huv
  rcases le_total v W.r with h|h
  · rw [W.v_before (huv.le.trans h),W.v_before h]
    exact W.spare_strict huv
  rcases le_total W.r u with hu|hu
  · rw [W.v_after hu,W.v_after h]
    linarith
  rw [W.v_before hu,W.v_after h]
  rcases hu.eq_or_lt with e|e
  · rw [e,spare,← τ]
    linarith
  exact (W.spare_strict e).trans_le (sub_le_sub_right h _)

theorem v_cont : Continuous W.vtime :=
  continuous_id.sub (W.t_smooth.continuous.comp (continuous_id.min continuous_const))

/-- The cumulative identity of (4), including either endpoint. -/
theorem balance (u : ℝ) : W.t (min u W.r) + W.vtime u = u := by unfold vtime; ring

end Cut

end Missing
