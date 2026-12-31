import AllAnswers
/-! One fixed family of tests gives all mark answers and all finite prices, for every subtarget of every machine in any continuous family. Every member has the same diary on the entire dark fibre. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory Metric
variable {P X : Type} [TopologicalSpace P] [MetricSpace X] {j : P → Baire}
variable {T : P → X → X} {v : P → X} {c : Hue → X} {q : P}
variable [Layout] {u : P → Tape}
variable {b : Word}

theorem joint_answers [CompactSpace X] [PolishSpace X] [PolishSpace P]
    (b : Word) (f : Continuous j) (w : Injective j)
    (h : Continuous c) (e : Surjective c) (r : continuousFamily T) (a : Continuous v) :
    ∃ u : P → Tape, Continuous u ∧ Injective u ∧ (∀ q, u q ∈ board) ∧
      ∀ q D, Diary nextBit (u q) (occasional b (decoded c) D) = tapeCalendar ∧
        (Chorus.found nextBit (u q) (occasional b (decoded c) D) ↔ Chorus.found (T q) (v q) D) ∧
        (∀ n, finiteTest nextBit (u q) (occasional b (decoded c) D) n ↔ finiteTest (T q) (v q) D n) ∧
        (Chorus.found nextBit (u q) (readTarget c D) ↔ Chorus.found (T q) (v q) D) ∧
        (∀ n, finiteTest nextBit (u q) (readTarget c D) n ↔ finiteTest (T q) (v q) D n) ∧
        (IsClopen D →
          (Diary nextBit (u q) (readTarget c D) ∈ central ↔ Diary (T q) (v q) D ∈ central)) := by
  obtain ⟨u,l,t,g,_,s⟩ := (every_question b h e).2.2.2.2.2 P j f w T v r a
  refine ⟨u,l,t,fun q => (g q).1,fun q D => ?_⟩
  obtain ⟨_,p,y,k⟩ := s q D
  have w' := lamp_marks (board_aligned (g q).1) (retained b c D) univ
  rw [inter_univ,inter_univ] at w'
  rw [occasional_alt]
  exact ⟨(lamp_diary (board_aligned (g q).1) (inter_subset_left _ _)).trans (g q).2.2,
    w'.1.trans p,fun n => (w'.2.1 n).trans (y n),k⟩

theorem survey_instrument [CompactSpace X] [Nonempty X] (b : Word) :
    ∃ c : Hue → X, Continuous c ∧ Surjective c ∧ SurjOn (decoded c) (exceptionPatch b) univ ∧
      (∀ D, closure (occasional b (decoded c) D) = torch ∧
        (IsOpen D → IsOpen (occasional b (decoded c) D))) ∧
      (∀ x, x ∉ exceptions b → ∀ D, Diary nextBit x (occasional b (decoded c) D) =
        Diary nextBit x torch) ∧
      ∀ x D W, Diary nextBit x (occasional b (decoded c) D) ∩ W ∈ central ↔
        Diary nextBit x torch ∩ W ∈ central := by
  obtain ⟨c,h,e⟩ := maps_onto X
  refine ⟨c,h,e,patch_onto _ e,occasional_open (decode_cont h) b,fun _ v => away_diary v _,
    fun x D W => ?_⟩
  rw [occasional_alt]
  exact all_restricted_diaries _ (inter_subset_left _ _) _
end
end Lens

#print axioms Lens.joint_answers
#print axioms Lens.survey_instrument
