import Paired.Spacing
import Paired.SmoothStep

/-! The rise is a series of complete smooth transitions. Restricting
the series to a cut in height gives a smooth function even across an
accumulation of gap endpoints. -/
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ContDiff
namespace Paired.Gap

variable {S : Set ℝ} {c m M x t u : ℝ}

def clock (S : Set ℝ) (c : ℝ) := cum (len c (S := S))

theorem clock_mono (h : Thin S) (hc : 0 < c) : Monotone (clock S c) :=
  prefix_mono (len_sum h c) (fun g => (len_pos h hc g).le)

theorem clock_gap (h : Thin S) (c : ℝ) (g : Gap S) :
    clock S c g.b = clock S c g.a + len c g := prefix_gap (len_sum h c) _

def step (c : ℝ) (g : Gap S) := rise (clock S c g.a) (len c g) g.size
def climb (S : Set ℝ) (m c y : ℝ) := m + ∑' g : Gap S, step c g y

theorem step_bounds (c : ℝ) (g : Gap S) (y : ℝ) : 0 ≤ step c g y ∧ step c g y ≤ g.size :=
  ⟨mul_nonneg g.pos.le (smoothTransition.nonneg _),
    mul_le_of_le_one_right g.pos.le (smoothTransition.le_one _)⟩

theorem step_sum (h : Thin S) (c y : ℝ) : Summable (fun g : Gap S => step c g y) :=
  Summable.of_nonneg_of_le (fun g => (step_bounds c g y).1)
    (fun g => (step_bounds c g y).2) (size_sum h)

theorem step_mono (h : Thin S) (hc : 0 < c) (g : Gap S) : Monotone (step c g) := by
  intro x y hxy
  exact mul_le_mul_of_nonneg_left (smoothTransition.monotone
    (mul_le_mul_of_nonneg_left (add_le_add_right hxy _) (inv_nonneg.mpr (len_pos h hc g).le))) g.pos.le

theorem climb_mono (h : Thin S) (hc : 0 < c) (m : ℝ) : Monotone (climb S m c) := by
  intro x y hxy
  exact add_le_add_left ((step_sum h c x).tsum_le_tsum (fun g => step_mono h hc g hxy)
    (step_sum h c y)) m

theorem step_before (h : Thin S) (hc : 0 < c) (g : Gap S) (ht : t ≤ clock S c g.a) :
    step c g t = 0 := by
  unfold step rise
  rw [smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
    (inv_nonneg.mpr (len_pos h hc g).le) (by linarith)),mul_zero]

theorem step_after (h : Thin S) (hc : 0 < c) (g : Gap S) (ht : clock S c g.b ≤ t) :
    step c g t = g.size := by
  unfold step rise
  rw [clock_gap h] at ht
  rw [smoothTransition.one_of_one_le ((le_inv_mul_iff₀ (len_pos h hc g)).mpr
      (by linarith)),mul_one]

theorem climb_at (h : Thin S) (hc : 0 < c) (hm : IsLeast S m) (hx : x ∈ S) :
    climb S m c (clock S c x) = x := by
  have he (g : Gap S) : step c g (clock S c x) = cut size x g := by
    unfold cut
    split
    next hb => exact step_after h hc g (clock_mono h hc hb)
    next hb => exact step_before h hc g (clock_mono h hc ((g.clear x hx).resolve_right hb))
  unfold climb
  simp_rw [he]
  change m + cum (@size S) x = x
  rw [volume_gaps h hm hx,add_sub_cancel]

theorem climb_before (h : Thin S) (hc : 0 < c) (ht : t ≤ 0) :
    climb S m c t = m := by
  have he (g : Gap S) : step c g t = 0 :=
    step_before h hc g (ht.trans (prefix_nonneg (fun u => (len_pos h hc u).le) _))
  simp [climb,he]

theorem climb_after (h : Thin S) (hc : 0 < c) (hm : IsLeast S m) (hM : IsGreatest S M)
    (ht : clock S c M ≤ t) : climb S m c t = M := by
  have hh (g : Gap S) : step c g t = step c g (clock S c M) := by
    have hi := clock_mono h hc (hM.2 g.right)
    rw [step_after h hc g (hi.trans ht),step_after h hc g hi]
  exact (congrArg (m+·) (tsum_congr hh)).trans (climb_at h hc hm hM.1)

theorem step_derivatives (h : Thin S) (hc : 0 < c) (k : ℕ) :
    ∃ v : Gap S → ℝ, Summable v ∧ ∀ g, 0 ≤ v g ∧
    ∀ y, ‖iteratedFDeriv ℝ k (step c g) y‖ ≤ v g := by
  obtain ⟨C,hC,hb⟩ := step_bound k
  refine ⟨_,(rates h hc k).mul_right C,?_⟩
  intro g
  have ha := g.pos
  have hl := len_pos h hc g
  refine ⟨by positivity,?_⟩
  intro y
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,step,rise_scale,← mul_assoc,
    norm_mul,Real.norm_eq_abs (g.size * _),abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (hb _) (by positivity)

theorem series_smooth (h : Thin S) (hc : 0 < c) (A : Set (Gap S)) :
    ContDiff ℝ ∞ (fun y => ∑' g : Gap S, (A.indicator (step c) g) y) := by
  classical
  choose v hv hh using step_derivatives h hc
  refine contDiff_tsum (f := A.indicator (step c)) (v := v) (N := ⊤)
    (fun g => ?_) (fun k _ => hv k) (fun k g x _ => ?_)
  · by_cases hg : g ∈ A
    · rw [indicator_of_mem hg]
      exact rise_smooth _ _ _
    rw [indicator_of_notMem hg]
    exact contDiff_const
  by_cases hg : g ∈ A
  · rw [indicator_of_mem hg]
    exact (hh k g).2 x
  rw [indicator_of_notMem hg,norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hz : iteratedDeriv k (0 : ℝ → ℝ) = 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [iteratedDeriv_succ,ih le_top];ext; simp
  rw [hz,Pi.zero_apply,norm_zero]
  exact (hh k g).1

theorem climb_smooth (h : Thin S) (hc : 0 < c) (m : ℝ) :
    ContDiff ℝ ∞ (climb S m c) := by
  have he := series_smooth h hc univ
  rw [indicator_univ] at he
  exact contDiff_const.add he

theorem climb_ramp (h : Thin S) (hc : 0 < c) (hm : IsLeast S m) (g : Gap S)
    (ht : t ∈ Icc (clock S c g.a) (clock S c g.b)) :
    climb S m c t = g.a + step c g t := by
  classical
  have he (u : Gap S) : step c u t =
      step c u (clock S c g.a) + if u = g then step c g t else 0 := by
    by_cases hu : u = g
    · subst u; rw [step_before h hc g le_rfl,if_pos rfl,zero_add]
    rw [if_neg hu,add_zero]
    rcases split hu with ha|ha
    · have hv := clock_mono h hc ha
      rw [step_after h hc u (hv.trans ht.1),step_after h hc u hv]
    have hv := clock_mono h hc ha
    rw [step_before h hc u (ht.2.trans hv),
      step_before h hc u ((clock_mono h hc g.up.le).trans hv)]
  unfold climb
  rw [tsum_congr he,(step_sum h c _).tsum_add (hasSum_ite_eq _ _).summable,
    ← add_assoc,← climb,climb_at h hc hm g.left,(hasSum_ite_eq g _).tsum_eq]

theorem climb_speed (h : Thin S) (hc : 0 < c) (hm : IsLeast S m) (hM : IsGreatest S M)
    (ht : t ∈ Icc 0 (clock S c M)) (hn : climb S m c t ∉ S) :
    0 < deriv (climb S m c) t := by
  have hb : climb S m c t ∈ Ioo m M := by
    have hm' := climb_before (m := m) h hc le_rfl
    have hM' := climb_after h hc hm hM le_rfl
    have ho := climb_mono h hc m
    exact ⟨lt_of_le_of_ne (hm'.symm.trans_le (ho ht.1)) (fun e => hn (e ▸ hm.1)),
      lt_of_le_of_ne ((ho ht.2).trans_eq hM') (fun e => hn (e.symm ▸ hM.1))⟩
  obtain ⟨g,hg⟩ := bracket h hm.1 hM.1 hb hn
  have ha : t ∈ Ioo (clock S c g.a) (clock S c g.b) := by
    constructor
    · exact lt_of_not_ge fun hh => hg.1.not_ge
        ((climb_mono h hc m hh).trans_eq (climb_at h hc hm g.left))
    exact lt_of_not_ge fun hh => hg.2.not_ge
      ((climb_at h hc hm g.right).symm.trans_le (climb_mono h hc m hh))
  have he : climb S m c =ᶠ[𝓝 t] fun x => g.a + step c g x := by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with x hx using climb_ramp h hc hm g (Ioo_subset_Icc_self hx)
  rw [he.deriv_eq,deriv_const_add]
  rw [clock_gap h] at ha
  exact rise_positive (len_pos h hc g) g.pos ha

theorem dense_times (h : Thin S) (hc : 0 < c) (hM : IsGreatest S M)
    (ht : 0 ≤ t) (hu : u ≤ clock S c M) (htu : t < u) :
    ∃ g : Gap S, ∃ y ∈ Ioo t u, y ∈ Ioo (clock S c g.a) (clock S c g.b) := by
  classical
  letI : Countable (Gap S) := Function.Injective.countable (index_inj h)
  let J := fun g : Gap S => Ioo (clock S c g.a) (clock S c g.b)
  have hd : Pairwise (Function.onFun Disjoint J) := by
    intro g v hgv
    apply disjoint_left.mpr
    intro y hy hv
    rcases split hgv with hh|hh
    · exact hy.2.not_ge ((clock_mono h hc hh).trans hv.1.le)
    exact hv.2.not_ge ((clock_mono h hc hh).trans hy.1.le)
  have he : volume (⋃ g, J g) = ENNReal.ofReal (clock S c M) := by
    have hj (g : Gap S) : volume (J g) = ENNReal.ofReal (len c g) := by
      rw [show J g = _ from rfl,Real.volume_Ioo,clock_gap h,add_sub_cancel_left]
    rw [measure_iUnion hd (fun g => measurableSet_Ioo),tsum_congr hj,
      ← ENNReal.ofReal_tsum_of_nonneg (fun g => (len_pos h hc g).le) (len_sum h c),
      clock,prefix_max hM]
  by_contra! hn
  have hh : Disjoint (⋃ g, J g) (Ioo t u) := by
    apply disjoint_left.mpr
    intro y hy ht'
    obtain ⟨g,hg⟩ := mem_iUnion.mp hy
    exact hn g y ht' hg
  have hs : (⋃ g, J g) ∪ Ioo t u ⊆ Ioo (0:ℝ) (clock S c M) := by
    apply union_subset _ (Ioo_subset_Ioo ht hu)
    refine iUnion_subset fun g => Ioo_subset_Ioo ?_ (clock_mono h hc (hM.2 g.right))
    exact prefix_nonneg (fun g => (len_pos h hc g).le) _
  have hm := measure_mono (μ := volume) hs
  rw [measure_union hh measurableSet_Ioo,he,Real.volume_Ioo,Real.volume_Ioo,sub_zero] at hm
  have hp : 0 ≤ clock S c M := ht.trans (htu.le.trans hu)
  rw [← ENNReal.ofReal_add hp (sub_nonneg.mpr htu.le),ENNReal.ofReal_le_ofReal_iff hp] at hm
  linarith

theorem climb_strict (h : Thin S) (hc : 0 < c) (hm : IsLeast S m) (hM : IsGreatest S M) :
    StrictMonoOn (climb S m c) (Icc 0 (clock S c M)) := by
  intro t ht u hu htu
  obtain ⟨g,y,hy,hg⟩ := dense_times h hc hM ht.1 hu.2 htu
  let z := min u (clock S c g.b)
  have hz : y < z := lt_min hy.2 hg.2
  have hz' : z ∈ Icc (clock S c g.a) (clock S c g.b) :=
    ⟨(hg.1.trans hz).le,min_le_right ..⟩
  apply lt_of_le_of_lt (climb_mono h hc m hy.1.le)
  apply lt_of_lt_of_le _ (climb_mono h hc m (min_le_left u (clock S c g.b)))
  rw [climb_ramp h hc hm g (Ioo_subset_Icc_self hg),climb_ramp h hc hm g hz']
  have hr (w : ℝ) (hw : w ∈ Icc (clock S c g.a) (clock S c g.b)) :
      (len c g)⁻¹ * (w + -clock S c g.a) ∈ Icc (0:ℝ) 1 := by
    have hl := len_pos h hc g
    rw [clock_gap h] at hw
    exact ⟨mul_nonneg (inv_nonneg.mpr hl.le) (by linarith [hw.1]),
      (inv_mul_le_iff₀ hl).mpr (by linarith [hw.2])⟩
  exact add_lt_add_left (mul_lt_mul_of_pos_left
    (step_strict (hr y (Ioo_subset_Icc_self hg)) (hr z hz')
      (mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr (len_pos h hc g)))) g.pos) _

theorem climb_limit (h : Thin S) (hc : 0 < c) (_hm : IsLeast S m) {x : ℝ} (hx : x ∈ S) :
    ContDiff ℝ ∞ (fun y => climb S m c (min y (clock S c x))) := by
  let A := {g : Gap S | g.b ≤ x}
  have he (y : ℝ) (g : Gap S) :
      step c g (min y (clock S c x)) = (A.indicator (step c) g) y := by
    by_cases hg : g ∈ A
    · rw [indicator_of_mem hg]
      rcases le_total y (clock S c x) with hy|hy
      · rw [min_eq_left hy]
      have hi := clock_mono h hc (show g.b ≤ x from hg)
      rw [min_eq_right hy,step_after h hc g hi,step_after h hc g (hi.trans hy)]
    have hi := clock_mono h hc ((g.clear x hx).resolve_right hg)
    rw [indicator_of_notMem hg,step_before h hc g ((min_le_right ..).trans hi)]
    rfl
  simp_rw [climb,he]
  exact contDiff_const.add (series_smooth h hc A)

theorem climb_start (h : Thin S) (hc : 0 < c) (hm : IsLeast S m) {x : ℝ} (hx : x ∈ S) :
    ContDiff ℝ ∞ (fun y => climb S m c (max y (clock S c x))) := by
  have he : (fun y => climb S m c (max y (clock S c x))) =
      fun y => climb S m c y - climb S m c (min y (clock S c x)) + x := by
    funext y
    rcases le_total y (clock S c x) with h₁|h₁
    · rw [max_eq_right h₁,min_eq_left h₁,climb_at h hc hm hx,sub_self,zero_add]
    rw [max_eq_left h₁,min_eq_right h₁,climb_at h hc hm hx,sub_add_cancel]
  rw [he]
  exact ((climb_smooth h hc m).sub (climb_limit h hc hm hx)).add contDiff_const

end Paired.Gap
