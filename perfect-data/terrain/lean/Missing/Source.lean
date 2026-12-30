import Paired.Conventions

/-! Rescale the smooth climb from Two summits, §10. In particular a cut
at a value in the compact set leaves smooth lower and upper pieces. -/

noncomputable section
open Filter MeasureTheory Set Topology Real Paired
open scoped ContDiff

namespace Missing

variable {E : Set ℝ}

/-- The numbers m and M are in metres, while h is in auxiliary units. -/
structure Source (E : Set ℝ) where
  m : ℝ
  M : ℝ
  hm : 0 < m
  hM : M < 800
  gap : m < M
  first : IsLeast E m
  last : IsGreatest E M
  h : ℝ → ℝ
  smooth : ContDiff ℝ ∞ h
  start : ∀ u ≤ 0, h u = 0
  finish : ∀ u ≥ 1/2, h u = 1
  mono : Monotone h
  strict : StrictMonoOn h (Icc 0 (1/2))
  moves : ∀ u ∈ Icc (0:ℝ) (1/2), m + (M-m) * h u ∉ E → 0 < deriv h u
  cut : ∀ s ∈ E, ∃ r ∈ Icc (0:ℝ) (1/2), m + (M-m) * h r = s ∧
    ContDiff ℝ ∞ (fun u => h (min u r)) ∧ ContDiff ℝ ∞ (fun u => h (max u r))

theorem has_source (hE : Thin E) (h₂ : E.Nontrivial) : Nonempty (Source E) := by
  obtain ⟨B⟩ := Layout.exists_layout hE
  have hgap : B.m < B.M := by
    obtain ⟨x,hx,y,hy,hxy⟩ := h₂
    by_contra! he
    exact hxy (by linarith [B.bottom.2 hx,B.bottom.2 hy,B.top.2 hx,B.top.2 hy])
  have hl : 0 < B.L := by
    by_contra! he
    have h := (B.H_before (u := 0) le_rfl).symm.trans (B.H_after he)
    exact hgap.ne h
  have hpos := sub_pos.mpr hgap
  let H := fun u => (B.H (2*B.L*u)-B.m)/(B.M-B.m)
  have hpt (u : ℝ) : B.m + (B.M-B.m)*H u = B.H (2*B.L*u) := by
    unfold H
    field_simp
    ring
  have htime {u : ℝ} (hu : u ∈ Icc (0:ℝ) (1/2)) : 2*B.L*u ∈ Icc 0 B.L :=
    ⟨mul_nonneg (by positivity) hu.1, by nlinarith [hu.2]⟩
  have harg : ContDiff ℝ ∞ (fun u : ℝ => 2*B.L*u) := by fun_prop
  refine ⟨⟨B.m,B.M,B.hm,B.hM,hgap,B.bottom,B.top,H,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact ((B.H_smooth.comp harg).sub contDiff_const).div_const _
  · intro u hu
    unfold H
    rw [B.H_before (mul_nonpos_of_nonneg_of_nonpos (by positivity) hu),sub_self,zero_div]
  · intro u hu
    unfold H
    rw [B.H_after (by nlinarith),div_self hpos.ne']
  · intro u v huv
    exact div_le_div_of_nonneg_right (sub_le_sub_right
      (Gap.climb_mono B.valid B.scale B.m (mul_le_mul_of_nonneg_left huv
        (show 0 ≤ 2*B.L by positivity))) B.m) hpos.le
  · intro u hu v hv huv
    exact div_lt_div_of_pos_right (sub_lt_sub_right
      (B.H_mono (htime hu) (htime hv) (mul_lt_mul_of_pos_left huv (by positivity))) _)
      hpos
  · intro u hu hn
    rw [hpt] at hn
    have hd := (((B.H_smooth.differentiable (by simp) (2*B.L*u)).hasDerivAt.comp u
      ((hasDerivAt_id' u).const_mul (2*B.L))).sub_const B.m).div_const (B.M-B.m)
    rw [show deriv H u = _ from hd.deriv]
    exact div_pos (mul_pos (B.H_speed (htime hu) hn) (by positivity)) hpos
  intro s hs
  let q : E := ⟨s,hs⟩
  let r := B.t q / (2*B.L)
  have hp : 0 < 2*B.L := by positivity
  have he : 2*B.L*r = B.t q := by unfold r; field_simp
  refine ⟨r,⟨div_nonneg (B.ht q).1 hp.le,
    (div_le_iff₀ hp).mpr (by linarith [(B.ht q).2])⟩,?_,?_,?_⟩
  · rw [hpt,he,B.H_at]
  · have h : (fun u => H (min u r)) =
        fun u => (B.lowPart q (2*B.L*u)-B.m)/(B.M-B.m) := by
      funext u
      simp only [H,mul_min_of_nonneg _ _ hp.le,he,Layout.lowPart]
    rw [h]
    exact ((B.low_smooth q |>.comp harg).sub contDiff_const).div_const _
  · have h : (fun u => H (max u r)) =
        fun u => (B.high q (2*B.L*u)-B.m)/(B.M-B.m) := by
      funext u
      simp only [H,mul_max_of_nonneg _ _ hp.le,he,Layout.high]
    rw [h]
    exact ((B.high_smooth q |>.comp harg).sub contDiff_const).div_const _

namespace Source
variable (H : Source E) {u : ℝ}

def metres (z : ℝ) := H.m + (H.M-H.m)*z

theorem range (u : ℝ) : H.h u ∈ Icc (0:ℝ) 1 := by
  constructor
  · rcases le_total u 0 with h|h
    · exact (H.start u h).ge
    exact (H.start 0 le_rfl).symm.trans_le (H.mono h)
  rcases le_total (1/2) u with h|h
  · exact (H.finish u h).le
  exact (H.mono h).trans_eq (H.finish _ le_rfl)

theorem pos (hu : 0 < u) (hu' : u ≤ 1/2) : 0 < H.h u :=
  (H.start 0 le_rfl).symm.trans_lt
    (H.strict (by norm_num) ⟨hu.le,hu'⟩ hu)

theorem bound : ∃ L : ℝ, 1 ≤ L ∧ (∀ u, deriv H.h u ≤ L) ∧
    ∀ x, deriv smoothTransition x ≤ L := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) (1/2)) (H.smooth.continuous_deriv (by simp)).continuousOn
  obtain ⟨D,_,hD⟩ := step_bound 1
  refine ⟨max 1 (max C D),le_max_left ..,?_,?_⟩
  · intro u
    by_cases hu : u ∈ Icc (0:ℝ) (1/2)
    · exact ((le_abs_self _).trans (by simpa using hC u hu)).trans
        ((le_max_left C D).trans (le_max_right _ _))
    have he : H.h =ᶠ[𝓝 u] fun _ => H.h u := by
      rcases not_and_or.mp (show ¬ (0 ≤ u ∧ u ≤ 1/2) from hu) with h|h
      · filter_upwards [ge_mem_nhds (lt_of_not_ge h)] with v hv
        rw [H.start v hv,H.start u (le_of_not_ge h)]
      filter_upwards [le_mem_nhds (lt_of_not_ge h)] with v hv
      rw [H.finish v hv,H.finish u (le_of_not_ge h)]
    rw [he.deriv_eq,deriv_const]
    exact zero_le_one.trans (le_max_left ..)
  intro x
  have hh : |deriv smoothTransition x| ≤ D := by
    simpa only [iteratedDeriv_one,Real.norm_eq_abs] using hD x
  exact ((le_abs_self _).trans hh).trans ((le_max_right C D).trans (le_max_right _ _))

end Source

/-- A single choice of speed bound and scale suffices for all retained heights. -/
structure Plan (E : Set ℝ) extends Source E where
  L : ℝ
  large : 1 ≤ L
  dh : ∀ u, deriv h u ≤ L
  ds : ∀ u, deriv smoothTransition u ≤ L

theorem has_plan (hE : Thin E) (h₂ : E.Nontrivial) : Nonempty (Plan E) := by
  obtain ⟨H⟩ := has_source hE h₂
  obtain ⟨L,hL,ha,hb⟩ := H.bound
  exact ⟨⟨H,L,hL,ha,hb⟩⟩

variable (P : Plan E)

def Plan.k := 1 / (1000*P.L)

theorem Plan.kpos : 0 < P.k := by
  have := P.large
  unfold k
  exact div_pos one_pos (by linarith)

theorem Plan.kL : P.k * P.L = 1/1000 := by
  have hp : 0 < P.L := by linarith [P.large]
  unfold k
  field_simp

theorem Plan.ksmall : P.k ≤ 1/1000 := by
  linarith [P.kL, mul_le_mul_of_nonneg_left P.large P.kpos.le]

/-- Choose a time of positive speed strictly before the cut. -/
structure Cut where
  r : ℝ
  hr : r ∈ Ioc (0:ℝ) (1/2)
  retained : P.metres (P.h r) ∈ E
  capped : ContDiff ℝ ∞ (fun u => P.h (min u r))
  floored : ContDiff ℝ ∞ (fun u => P.h (max u r))
  p : ℝ
  hp : p ∈ Ioo 0 r
  speed : 0 < deriv P.h p

theorem cut_for {s : ℝ} (hs : s ∈ E \ {P.m}) :
    ∃ W : Cut P, P.metres (P.h W.r) = s := by
  obtain ⟨r,hr,he,hc,hf⟩ := P.cut s hs.1
  have hrp : 0 < r := lt_of_not_ge fun h => by
    rw [P.start _ h,mul_zero,add_zero] at he
    exact hs.2 he.symm
  obtain ⟨p,hp,hd⟩ := exists_deriv_eq_slope P.h hrp P.smooth.continuous.continuousOn
    (P.smooth.differentiable (by simp)).differentiableOn
  have hdp : 0 < deriv P.h p := by
    rw [hd, P.start _ le_rfl,sub_zero,sub_zero]
    exact div_pos (P.toSource.pos hrp hr.2) hrp
  exact ⟨⟨r,⟨hrp,hr.2⟩,by rw [Source.metres,he]; exact hs.1,hc,hf,p,hp,hdp⟩,he⟩

end Missing
