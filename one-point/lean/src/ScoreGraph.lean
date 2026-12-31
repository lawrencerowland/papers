import ScoringBorel
/-! The relation assigning a permitted root answer to each script is analytic. Its sections are nonempty subsets of two fixed colours. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {U V : Set Script} {x c : Script} {u v : Score}

theorem scoreBorel {D : Type} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D]
    {g i₀ : D → Script} {r s : D → Score} (a : Continuous g) (i : Continuous i₀) (b : Continuous r) (d : Continuous s) :
    MeasurableSet {x | records (g x) (i₀ x) (r x) (s x)} := by
  have z (p : IndexPath) (n : ℕ) : Continuous (fun x => g x p n) :=
    (continuous_apply n).comp ((continuous_apply p).comp a)
  have f (p) : MeasurableSet {x | r x p = true} :=
    (isClosed_eq ((continuous_apply _).comp b) continuous_const).measurableSet
  have e (p : IndexPath) : MeasurableSet {x | p ∈ verdict (g x) (i₀ x) (selected (s x))} := by
    simp only [verdict,mem_setOf,setOf_or]
    refine MeasurableSet.union (bAnd (isClosed_eq (z p _) continuous_const).measurableSet ?_)
      (bAnd (isClosed_eq (z p _) continuous_const).measurableSet ?_)
    · exact bEx fun j => bAnd (isClosed_eq (z p _) continuous_const).measurableSet
        (((choose_spec open_index).1 j).preimage i).measurableSet
    · exact bAll fun i => (isClosed_eq ((continuous_apply (p ++ [i])).comp d)
        (continuous_const (y:=true))).measurableSet.compl
  unfold records
  simp only [iff_iff_implies_and_implies]
  exact bAll fun p => bAnd (bImp (f p) (e p)) (bImp (e p) (f p))

def answerColour (b : Bool) : Hue := if b then dot 0 else dot 1

theorem two_colours : Injective answerColour := by
  intro x y h
  cases x <;> cases y
  · rfl
  · exact (one_ne_zero (dot_inj (show dot 1 = dot 0 from h))).elim
  · exact (zero_ne_one (dot_inj (show dot 0 = dot 1 from h))).elim
  · rfl

def allowedScores := {p : Script × Hue | ∃ b, canScore p.1 b ∧ p.2 = answerColour b}

theorem analytic_scores : AnalyticSet allowedScores := by
  let W := {p : Script × Score × Score | scored p.1 p.1 p.2.1 p.2.2}
  let f := fun p : Script × Score × Score => (p.1,answerColour (p.2.1 []))
  have e : allowedScores = f '' W := by
    ext p
    constructor
    · rintro ⟨b,⟨u,v,h,rfl⟩,w⟩
      exact ⟨(p.1,u,v),h,Prod.ext rfl w.symm⟩
    · rintro ⟨⟨x,u,v⟩,h,rfl⟩
      exact ⟨_,⟨u,v,h,rfl⟩,rfl⟩
  have c : Continuous answerColour := continuous_of_discreteTopology
  have t : Continuous f :=
    continuous_fst.prod_mk (c.comp ((continuous_apply _).comp continuous_snd.fst))
  have r : MeasurableSet W :=
    bAnd (scoreBorel continuous_fst continuous_fst continuous_snd.fst continuous_snd.snd)
      (scoreBorel continuous_fst continuous_fst continuous_snd.snd continuous_snd.fst)
  rw [e]
  exact r.analyticSet.image_of_continuous t

theorem no_colour (f : Script → Hue) (e : ∀ x, (x,f x) ∈ allowedScores) :
    ¬MeasurableSet {x | f x = answerColour true} := by
  intro d
  apply diagonal_score d
  intro x
  obtain ⟨b,q,r⟩ := e x
  change f x = answerColour b at r
  have a : decide (x ∈ {x | f x = answerColour true}) = b := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,mem_setOf,r,two_colours.eq_iff]
  rwa [a]
end
end Lens

#print axioms Lens.scoreBorel
#print axioms Lens.two_colours
#print axioms Lens.analytic_scores
#print axioms Lens.no_colour
