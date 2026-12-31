import Mate
import Forest
/-! One comparison always suffices. Even choosing the first digit of a colour that works is impossible by a Borel rule. The other digits carry no hidden choice. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout]
open MeasureTheory

theorem script_input : ∃ j : Script → Baire, Continuous j ∧ Injective j := by
  obtain ⟨g,b⟩ := exists_surjective_nat (IndexPath × ℕ)
  let f : Script → Word := fun x n => x (g n).1 (g n).2
  have c : Continuous f :=
    continuous_pi (fun _ => (continuous_apply _).comp (continuous_apply _))
  have r : Injective f := by
    intro x y h
    funext i t
    obtain ⟨n,e⟩ := b (i,t)
    have a := congrFun h n
    simpa only [f,e] using a
  obtain ⟨j,p,q⟩ := bit_path
  exact ⟨_,p.comp c,q.comp r⟩

def choiceOffer (f : Script → Tape) :=
  Continuous f ∧ (∀ x, f x ∈ board ∧ f x ∈ strip) ∧
  (∀ x z, mate nextBit torch screen (f x) z ↔ (x,z) ∈ allowedScores)

theorem offers_exist : ∃ f, choiceOffer f := by
  obtain ⟨j,v,w⟩ := script_input
  obtain ⟨f,c,a,_,h⟩ := alone v w analytic_scores
  exact ⟨f,c,a,h⟩

theorem single_always {f : Script → Tape} (h : choiceOffer f) (x : Script) :
    finiteTest nextBit (f x) torch 0 := by
  obtain ⟨b,w⟩ := covers_every x
  obtain ⟨y,s,_,p⟩ := (h.2.2 x _).mpr ⟨b,w,rfl⟩
  refine ⟨fun _ => y,range_subset_iff.mpr (fun _ => s),?_⟩
  have r : range (fun _ : Fin 1 => y) = {y} := by
    ext z
    exact ⟨by rintro ⟨i,rfl⟩;exact rfl,by rintro rfl;exact ⟨0,rfl⟩⟩
  rw [r]
  exact Chorus.singleton_back continuous_next tape_minimal p

theorem digit_test {x : Script} {z : Hue} (h : (x,z) ∈ allowedScores) :
    z 0 = 1 ↔ z = answerColour true := by
  obtain ⟨b,_,e⟩ := h
  change z = answerColour b at e
  rw [e,two_colours.eq_iff]
  cases b <;> simp [answerColour,dot]

theorem no_first_digit {f : Script → Tape} (h : choiceOffer f) (g : Script → Hue)
    (b : ∀ x, mate nextBit torch screen (f x) (g x)) :
    ¬ MeasurableSet {x | g x 0 = 1} := by
  have t (x) := (h.2.2 x _).mp (b x)
  rw [show {x | g x 0 = 1} = {x | g x = answerColour true} from Set.ext (fun x => digit_test (t x))]
  exact no_colour g t

theorem no_measurable_choice {f : Script → Tape} (h : choiceOffer f) (g : Script → Tape)
    (r : ∀ x, g x ∈ torch ∧ Chorus.nearPair nextBit (f x) (g x))
    [MeasurableSpace Tape] [BorelSpace Tape] : ¬Measurable g := by
  intro u
  have l : Continuous (fun y : Tape => screen y 0) := by
    have g : Continuous (fun z : Hue => z 0) := continuous_apply 0
    exact g.comp screen_cont
  exact no_first_digit h (screen ∘ g) (fun x => ⟨_,(r x).1,rfl,(r x).2⟩)
    (u (isClosed_eq l continuous_const).measurableSet)

theorem red_blue_selection : ∃ f : Script → Tape, Continuous f ∧
    (∀ x, f x ∈ strip ∧ finiteTest nextBit (f x) torch 0) ∧
    (∀ x z, mate nextBit torch screen (f x) z → z = dot 0 ∨ z = dot 1) ∧
    (∀ g : Script → Hue, (∀ x, mate nextBit torch screen (f x) (g x)) →
      ¬MeasurableSet {x | g x 0 = 1}) := by
  obtain ⟨f,h⟩ := offers_exist
  refine ⟨f,h.1,fun x => ⟨(h.2.1 x).2,single_always h x⟩,fun x z b => ?_,no_first_digit h⟩
  obtain ⟨u,_,e⟩ := (h.2.2 x z).mp b
  cases u
  · exact Or.inr e
  · exact Or.inl e
end
end Lens

#print axioms Lens.script_input
#print axioms Lens.offers_exist
#print axioms Lens.single_always
#print axioms Lens.digit_test
#print axioms Lens.no_first_digit
#print axioms Lens.no_measurable_choice
#print axioms Lens.red_blue_selection
