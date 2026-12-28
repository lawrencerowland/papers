import Certificate.Blockers

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Route.Design

variable {ι : Type} {S E : Finset ι} {i j : ι}
variable {d l u w a : ι → ℝ} {M R b z : ℝ}

variable [DecidableEq ι]

def revealed (E : Finset ι) (a v : ι → ℝ) (i : ι) := if i ∈ E then a i else v i

def after (S E : Finset ι) (d l u a : ι → ℝ) (M R : ℝ) :=
  risk S d (revealed E a l) (revealed E a u) M R

/-- A measured option cannot itself remain an unresolved competitor.
Every unmeasured option is tested against the original upper endpoints. -/
def remaining (S E : Finset ι) (d l u : ι → ℝ) (M R : ℝ) :=
  ⋃ i ∈ S \ E, block S d l u M R i

theorem remaining_iff :
    b ∈ remaining S E d l u M R ↔ ∃ i ∈ S, i ∉ E ∧ b ∈ block S d l u M R i := by
  simp only [remaining,mem_iUnion,exists_prop,Finset.mem_sdiff,and_assoc]

theorem after_subset (hr : 1 ≤ R) (hd : ∀ i ∈ S, 0 < d i)
    (ha : possible S l u a) : after S E d l u a M R ⊆ remaining S E d l u M R := by
  intro b h
  obtain ⟨i,hi,hb⟩ := risk_iff.mp h
  have he : i ∉ E := by
    intro he
    have hl := hb.2.1
    have hu := blocks_self hr (hd i hi) hi hb
    simp only [revealed,if_pos he] at hl hu
    exact not_le.mpr hu hl
  refine remaining_iff.mpr ⟨i,hi,he,hb.1,by simpa only [revealed,if_neg he] using hb.2.1,
      hb.2.2.1,?_⟩
  intro j hj he'
  apply (hb.2.2.2 j hj he').trans_le
  unfold revealed
  split
  · exact (ha j hj).2
  exact le_rfl

theorem high_exact (hr : 1 ≤ R) (hd : ∀ i ∈ S, 0 < d i)
    (hw : ∀ i ∈ S, l i ≤ u i) (E : Finset ι) :
    after S E d l u u M R = remaining S E d l u M R := by
  apply Set.Subset.antisymm (after_subset hr hd (fun _ hi => ⟨hw _ hi,le_rfl⟩))
  intro b h
  obtain ⟨i,hi,he,hb⟩ := remaining_iff.mp h
  refine risk_iff.mpr ⟨i,hi,hb.1,by simpa only [revealed,if_neg he] using hb.2.1,
      hb.2.2.1,?_⟩
  intro j hj h'
  simpa only [revealed,ite_self] using hb.2.2.2 j hj h'

def threats (S : Finset ι) (d l u : ι → ℝ) (M R b : ℝ) : Finset ι := by
  classical
  exact S.filter (fun i => b ∈ block S d l u M R i)

theorem count_iff (hr : 1 ≤ R) (hd : ∀ i ∈ S, 0 < d i)
    (hw : ∀ i ∈ S, l i ≤ u i) (E : Finset ι) :
    (∀ a, possible S l u a → b ∉ after S E d l u a M R) ↔
      threats S d l u M R b ⊆ E := by
  classical
  constructor
  · intro h i hi
    obtain ⟨hi',hb⟩ := Finset.mem_filter.mp hi
    by_contra he
    apply h u (fun _ ht => ⟨hw _ ht,le_rfl⟩)
    rw [high_exact hr hd hw]
    exact remaining_iff.mpr ⟨i,hi',he,hb⟩
  intro ht a ha he
  obtain ⟨i,hi,hne,hb⟩ := remaining_iff.mp (after_subset hr hd ha he)
  exact hne (ht (Finset.mem_filter.mpr ⟨hi,hb⟩))

/-- At a fixed budget this count is necessary even for a selector that
could tailor its chosen labels to all the undisclosed readings.
Measuring the original threats, chosen in advance, suffices. -/
theorem count_exact (hr : 1 ≤ R) (hd : ∀ i ∈ S, 0 < d i)
    (hw : ∀ i ∈ S, l i ≤ u i) (M b : ℝ) :
    let B := threats S d l u M R b
    (∀ a, possible S l u a → b ∉ after S B d l u a M R) ∧
    ∀ select : (ι → ℝ) → Finset ι,
      (∀ a, possible S l u a → b ∉ after S (select a) d l u a M R) →
      B.card ≤ (select u).card := by
  classical
  dsimp only
  refine ⟨(count_iff hr hd hw _).mpr (Finset.Subset.refl _),?_⟩
  intro select ok
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi',hb⟩ := Finset.mem_filter.mp hi
  by_contra he
  apply ok u (fun _ ht => ⟨hw _ ht,le_rfl⟩)
  rw [high_exact hr hd hw]
  exact remaining_iff.mpr ⟨i,hi',he,hb⟩

end Route.Design
