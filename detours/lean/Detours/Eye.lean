import Detours.Area

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour


namespace Eye

/-- A compact field of candidates at a fixed bearing. Heights may include
any correction independent of the height of the eye. -/
structure Scene (K : Type) [TopologicalSpace K] where
  z : K → ℝ
  r : K → ℝ
  height : Continuous z
  distance : Continuous r
  positive : ∀ i, 0 < r i

variable {K : Type} [TopologicalSpace K] (T : Scene K)

def ray (E : ℝ) (i : K) := (T.z i-E)/T.r i
def horizon (E : ℝ) := sSup (Set.range (ray T E))
def source (E : ℝ) (i : K) := ∀ j : K, ray T E j ≤ ray T E i
def response (i : K) := -(T.r i)⁻¹

theorem rate : Continuous (response T) := (T.distance.inv₀ (fun i => (T.positive i).ne')).neg

variable {T} {E H : ℝ} {i j : K}

theorem wins (hi : source T E i) : horizon T E = ray T E i := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨i,rfl⟩,?_⟩
  rintro _ ⟨k,rfl⟩
  exact hi k

theorem change (T : Scene K) (E H : ℝ) (i : K) :
    ray T H i - ray T E i = (H-E)*response T i := by
  unfold ray response
  rw [← sub_div,div_eq_mul_inv]
  ring

theorem bracket (h : E < H) (hi : source T E i) (hj : source T H j) :
    response T i ≤ (horizon T H-horizon T E)/(H-E) ∧
      (horizon T H-horizon T E)/(H-E) ≤ response T j := by
  rw [wins hi,wins hj,le_div_iff₀ (sub_pos.mpr h),div_le_iff₀ (sub_pos.mpr h),
    mul_comm (response T i), mul_comm (response T j),← change,← change]
  exact ⟨sub_le_sub (hj i) le_rfl,sub_le_sub le_rfl (hi j)⟩

theorem range_bracket (h : E < H) (hi : source T E i) (hj : source T H j) :
    0 < horizon T E - horizon T H ∧
    T.r i ≤ (H-E)/(horizon T E-horizon T H) ∧
    (H-E)/(horizon T E-horizon T H) ≤ T.r j := by
  obtain ⟨ha,hb⟩ := bracket h hi hj
  have hp := T.positive i
  have hq := T.positive j
  rw [response,le_div_iff₀ (sub_pos.mpr h),← neg_mul_eq_neg_mul,inv_mul_eq_div] at ha
  rw [response,div_le_iff₀ (sub_pos.mpr h),← neg_mul_eq_neg_mul,inv_mul_eq_div] at hb
  have ha' : horizon T E - horizon T H ≤ (H-E)/T.r i := by linarith
  have hb' : (H-E)/T.r j ≤ horizon T E - horizon T H := by linarith
  have hv := (div_pos (sub_pos.mpr h) hq).trans_le hb'
  exact ⟨hv,(le_div_iff₀ hv).mpr (by rw [mul_comm]; exact (le_div_iff₀ hp).mp ha'),
    (div_le_iff₀ hv).mpr (by rw [mul_comm];exact (div_le_iff₀ hq).mp hb')⟩

theorem graph (T : Scene K) : IsClosed {x : ℝ × K | source T x.1 x.2} := by
  simp only [source,setOf_forall]
  refine isClosed_iInter fun j => isClosed_le ?_ ?_
  · exact (continuous_const.sub continuous_fst).div continuous_const (fun _ => (T.positive j).ne')
  exact ((T.height.comp continuous_snd).sub continuous_fst).div (T.distance.comp continuous_snd)
    (fun p => (T.positive p.2).ne')

variable [CompactSpace K] [Nonempty K]

theorem exists_source (T : Scene K) (E : ℝ) : ∃ i, source T E i := by
  have h : Continuous (ray T E) :=
    (T.height.sub continuous_const).div T.distance (fun i => (T.positive i).ne')
  obtain ⟨i,_,hi⟩ := isCompact_univ.exists_isMaxOn univ_nonempty h.continuousOn
  exact ⟨i,fun j => hi (mem_univ j)⟩

theorem limits (T : Scene K) (E : ℝ) :
    (∃ i, source T E i ∧ ∀ k, source T E k → T.r i ≤ T.r k) ∧
    (∃ j, source T E j ∧ ∀ k, source T E k → T.r k ≤ T.r j) := by
  have hc : IsCompact {i | source T E i} :=
    ((graph T).preimage (continuous_const.prodMk continuous_id)).isCompact
  obtain ⟨i,hi,hl⟩ := hc.exists_isMinOn (exists_source T E) T.distance.continuousOn
  obtain ⟨j,hj,hr⟩ := hc.exists_isMaxOn (exists_source T E) T.distance.continuousOn
  exact ⟨⟨i,hi,fun _ h => hl h⟩,j,hj,fun _ h => hr h⟩

omit [Nonempty K] in
theorem persist {U : Set K} (ho : IsOpen U) (h : ∀ k, source T E k → k ∈ U) :
    ∀ᶠ e in 𝓝 E, ∀ k, source T e k → k ∈ U := by
  let A := {p : ℝ × K | source T p.1 p.2} ∩ Prod.snd ⁻¹' Uᶜ
  have hc : IsClosed (Prod.fst '' A) := isClosedMap_fst_of_compactSpace A
    ((graph T).inter (ho.isClosed_compl.preimage continuous_snd))
  have hh : E ∉ Prod.fst '' A := by
    rintro ⟨⟨e,k⟩,⟨hs,ht⟩,rfl⟩
    exact ht (h k hs)
  filter_upwards [hc.isOpen_compl.mem_nhds hh] with e he k hk
  exact by_contra fun hu => he ⟨(e,k),⟨hk,hu⟩,rfl⟩


omit [CompactSpace K] [Nonempty K] in
theorem response_le (h : T.r i ≤ T.r j) : response T i ≤ response T j :=
  neg_le_neg ((inv_le_inv₀ (T.positive j) (T.positive i)).mpr h)

theorem from_right (hj : source T E j) (hg : ∀ k, source T E k → T.r k ≤ T.r j) :
    HasDerivWithinAt (horizon T) (response T j) (Ioi E) E := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine Tendsto.mono_left (x := 𝓝[>] E) ?_ (nhdsWithin_mono _ diff_subset)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with e he
    obtain ⟨k,hk⟩ := exists_source T e
    rw [slope_def_field]
    exact hb.trans_le (bracket he hj hk).1
  intro b hb
  have hu := persist (U := {k | response T k < b}) (isOpen_lt (rate T) continuous_const)
    (T := T) (E := E) (fun k hk => (response_le (hg k hk)).trans_lt hb)
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds hu] with e he hm
  obtain ⟨k,hk⟩ := exists_source T e
  rw [slope_def_field]
  exact (bracket he hj hk).2.trans_lt (hm k hk)

theorem from_left (hi : source T E i) (hg : ∀ k, source T E k → T.r i ≤ T.r k) :
    HasDerivWithinAt (horizon T) (response T i) (Iio E) E := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine Tendsto.mono_left (x := 𝓝[<] E) ?_ (nhdsWithin_mono _ diff_subset)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have hu := persist (U := {k | b < response T k}) (isOpen_lt continuous_const (rate T))
      (T := T) (E := E) (fun k hk => hb.trans_le (response_le (hg k hk)))
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds hu] with e he hm
    obtain ⟨k,hk⟩ := exists_source T e
    rw [slope_def_field,← neg_sub (horizon T E),← neg_sub E,neg_div_neg_eq]
    exact lt_of_lt_of_le (hm k hk) (bracket he hk hi).1
  intro b hb
  filter_upwards [self_mem_nhdsWithin] with e he
  obtain ⟨k,hk⟩ := exists_source T e
  rw [slope_def_field,← neg_sub (horizon T E),← neg_sub E,neg_div_neg_eq]
  exact (bracket he hk hi).2.trans_lt hb

theorem eye_test (T : Scene K) (E : ℝ) :
    ∃ i j, source T E i ∧ source T E j ∧
      (∀ k, source T E k → T.r i ≤ T.r k ∧ T.r k ≤ T.r j) ∧
      HasDerivWithinAt (horizon T) (-(T.r i)⁻¹) (Iio E) E ∧
      HasDerivWithinAt (horizon T) (-(T.r j)⁻¹) (Ioi E) E := by
  obtain ⟨⟨i,hi,hl⟩,⟨j,hj,hr⟩⟩ := limits T E
  exact ⟨i,j,hi,hj,fun k hk => ⟨hl k hk,hr k hk⟩,from_left hi hl,from_right hj hr⟩

end Eye
end Detours
