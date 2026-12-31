import ExceptionalPatch
import DiaryLimits
/-! Surveying a start can learn the membership of at most one value. Equality of all positive records on an arbitrary collection of starts is exactly equality on the sampled values. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable [Layout] {x y z : Tape} {U V K : Set Tape} {t n m : ℕ} {b : Word}
variable {X : Type} {D E : Set X} {f : Tape → X}

def inspected (b : Word) (f : Tape → X) (P : Set Tape) :=
  {z | ∃ x ∈ P, ∃ n : ℕ, 0 < n ∧ nextBit^[n] x ∈ exceptionPatch b ∧ f (nextBit^[n] x) = z}

def sameSurvey (b : Word) (f : Tape → X) (P : Set Tape) (D E : Set X) :=
  ∀ x ∈ P, Diary nextBit x (occasional b f D) = Diary nextBit x (occasional b f E)

theorem inside_patch (w : y ∈ exceptionPatch b) :
    y ∈ occasional b f D ↔ f y ∈ D :=
  ⟨fun v => v.2.resolve_left (fun n => n w),fun h => ⟨w.2.1,Or.inr h⟩⟩

theorem survey_exact {P : Set Tape} :
    sameSurvey b f P D E ↔ ∀ z ∈ inspected b f P, z ∈ D ↔ z ∈ E := by
  constructor
  · rintro h _ ⟨x,u,n,p,w,rfl⟩
    have v := Set.ext_iff.mp (h x u) n
    simp only [Diary,mem_setOf_eq,p,true_and,inside_patch w] at v
    exact v
  · intro h x u
    ext n
    refine and_congr_right fun p => ?_
    by_cases w : nextBit^[n] x ∈ exceptionPatch b
    · exact (inside_patch w).trans
        ((h _ ⟨x,u,n,p,w,rfl⟩).trans (inside_patch w).symm)
    · simp only [occasional,mem_inter_iff,mem_union,mem_compl_iff,w,not_false_eq_true,true_or]

theorem one_answer (b : Word) (f : Tape → X) (x : Tape) :
    (inspected b f {x}).Subsingleton := by
  rintro _ ⟨_,rfl,n,_,v,rfl⟩ _ ⟨_,rfl,m,_,w,rfl⟩
  rw [one_date _ (show nextBit^[n] _ ∈ alignedStarts from v.1)
    (show nextBit^[m] _ ∈ alignedStarts from w.1)]

theorem few_answers (b : Word) (f : Tape → X) {P : Set Tape} (a : P.Countable) :
    (inspected b f P).Countable := by
  apply (a.biUnion fun x _ => (one_answer b f x).countable).mono
  rintro _ ⟨x,v,t,l,g,rfl⟩
  exact mem_iUnion₂.mpr ⟨x,v,x,mem_singleton _,t,l,g,rfl⟩

theorem sampling_needed [TopologicalSpace X] [T1Space X] {P : Set Tape} :
    (∀ D E : Set X, IsOpen D → IsOpen E → sameSurvey b f P D E → D = E) ↔
      inspected b f P = univ := by
  constructor
  · intro h
    apply eq_univ_of_forall
    intro z
    by_contra e
    have d : univ = ({z} : Set X)ᶜ := by
      refine h _ _ isOpen_univ isOpen_compl_singleton (survey_exact.mpr ?_)
      intro x v
      exact iff_of_true (mem_univ _) (fun q => e ((mem_singleton_iff.mp q) ▸ v))
    exact (show z ∈ ({z} : Set X)ᶜ by rw [←d];exact mem_univ _) (mem_singleton _)
  · intro a D E _ _ w
    exact Set.ext fun z => survey_exact.mp w z (by rw [a];exact mem_univ _)
end
end Lens

#print axioms Lens.inside_patch
#print axioms Lens.survey_exact
#print axioms Lens.one_answer
#print axioms Lens.few_answers
#print axioms Lens.sampling_needed
