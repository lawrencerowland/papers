import Certificate.Reading

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Route.Design

variable {ι : Type} {S E : Finset ι} {i j : ι}
variable {d l u w a : ι → ℝ} {M R b z : ℝ}

theorem measurable_block (S : Finset ι) (d l u : ι → ℝ) (M R : ℝ) (i : ι) :
    MeasurableSet (block S d l u M R i) := by
  apply Set.OrdConnected.measurableSet
  constructor
  intro a ha b hb z hz
  exact ⟨ha.1.trans hz.1,ha.2.1.trans hz.1,ha.2.2.1,
    fun j hj h => hz.2.trans_lt (hb.2.2.2 j hj h)⟩

theorem block_within (hr : 1 ≤ R) (hd : 0 < d i) (hi : i ∈ S) :
    block S d l u M R i ⊆ Ico (l i) (u i) :=
  fun _ h => ⟨h.2.1,blocks_self hr hd hi h⟩

theorem finite_risk (hr : 1 ≤ R) (hd : ∀ i ∈ S, 0 < d i)
    (l u : ι → ℝ) (M : ℝ) : volume (risk S d l u M R) ≠ ∞ := by
  apply ne_of_lt
  apply measure_biUnion_lt_top (f:=block S d l u M R) S.finite_toSet
  intro i hi
  apply (measure_mono (block_within hr (hd _ hi) hi)).trans_lt
  rw [Real.volume_Ico]
  exact ENNReal.ofReal_lt_top

variable [DecidableEq ι]

theorem sub_risk : remaining S E d l u M R ⊆ risk S d l u M R := by
  intro b hb
  obtain ⟨i,hi,_,h⟩ := remaining_iff.mp hb
  exact risk_iff.mpr ⟨i,hi,h⟩

theorem measurable_remaining (S E : Finset ι) (d l u : ι → ℝ) (M R : ℝ) :
    MeasurableSet (remaining S E d l u M R) :=
  (S \ E).finite_toSet.measurableSet_biUnion (fun i _ => measurable_block S d l u M R i)

def exclusive (S : Finset ι) (d l u : ι → ℝ) (M R : ℝ) (i : ι) :=
  risk S d l u M R \ remaining S {i} d l u M R

theorem exclusive_iff :
    b ∈ exclusive S d l u M R i ↔ threats S d l u M R b = {i} := by
  classical
  rw [exclusive,Set.mem_diff,risk_iff,remaining_iff]
  constructor
  · rintro ⟨⟨j,hj,hb⟩,hn⟩
    have he : ∀ j ∈ S, b ∈ block S d l u M R j → j ∈ ({i} : Finset ι) :=
      fun j hj hb => Classical.byContradiction (fun e => hn ⟨j,hj,e,hb⟩)
    have hij := Finset.mem_singleton.mp (he j hj hb)
    subst j
    apply Finset.Subset.antisymm
    · exact fun j hj' => he j (Finset.mem_filter.mp hj').1 (Finset.mem_filter.mp hj').2
    exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hj,hb⟩)
  intro h
  obtain ⟨hi,hb⟩ := Finset.mem_filter.mp
    (show i ∈ threats S d l u M R b by rw [h];simp)
  refine ⟨⟨i,hi,hb⟩,?_⟩
  rintro ⟨j,hj,hn,hj'⟩
  apply hn
  rw [← h]
  exact Finset.mem_filter.mpr ⟨hj,hj'⟩

/-- At a known table, choose the label with the largest set of budgets
where it is the only obstacle. This gives the guaranteed reduction in
length of the unresolved budget set, with equality in the worst case. -/
theorem single_gain (hr : 1 ≤ R) (hd : ∀ i ∈ S, 0 < d i)
    (hw : ∀ i ∈ S, l i ≤ u i) (M : ℝ) (i : ι) :
    IsLeast {v | ∃ a, possible S l u a ∧
      volume.real (risk S d l u M R) - volume.real (after S {i} d l u a M R) = v}
      (volume.real (exclusive S d l u M R i)) := by
  have hu : possible S l u u := fun _ hj => ⟨hw _ hj,le_rfl⟩
  have fin := finite_risk hr hd l u M
  rw [exclusive,measureReal_diff sub_risk (measurable_remaining _ _ _ _ _ _ _) fin]
  refine ⟨⟨u,hu,by rw [high_exact hr hd hw]⟩,?_⟩
  rintro _ ⟨a,ha,rfl⟩
  exact sub_le_sub_left (measureReal_mono (after_subset hr hd ha)
    (ne_top_of_le_ne_top fin (measure_mono sub_risk))) _

/-- For any selection rule, the labels it would choose if every value was
at its upper endpoint make at least as good a worst-case fixed list.
This is set inclusion, so any monotone penalty on missed budgets works. -/
theorem fixed_suffices (hr : 1 ≤ R) (hd : ∀ i ∈ S, 0 < d i)
    (hw : ∀ i ∈ S, l i ≤ u i) (M : ℝ) (select : (ι → ℝ) → Finset ι) :
    ∀ a, possible S l u a →
      after S (select u) d l u a M R ⊆ after S (select u) d l u u M R := by
  intro a ha
  rw [high_exact hr hd hw]
  exact after_subset hr hd ha

end Route.Design
