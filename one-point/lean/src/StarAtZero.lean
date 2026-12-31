import NoOtherPlan
import EachIdeal
/-! A positive idempotent fixing all the pins sends the start back to the initial section, with the lamp flag on and a blank badge. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {p q : Inside.Beta} {L R : Set Inside.Beta} {s : Dressed} {t : ℕ}

def insignia (x : RowState) := (x.val 0).1.1
def tint (x : RowState) := (x.val 0).1.2.1
def starSet := insert (0 : Hue) (range dot)

theorem insignia_cont : Continuous insignia :=
  continuous_fst.comp (continuous_fst.comp ((continuous_apply _).comp continuous_subtype_val))

theorem tint_cont : Continuous tint :=
  continuous_fst.comp (continuous_snd.comp (continuous_fst.comp
    ((continuous_apply _).comp continuous_subtype_val)))

theorem star_closed : IsClosed starSet := by
  have a : Tendsto dot atTop (𝓝 (0 : Hue)) :=
    (show Continuous (fun y : RowLabel => y.2.1) from
      continuous_fst.comp continuous_snd).continuousAt.tendsto.comp pins_converge
  exact a.isCompact_insert_range.isClosed

theorem one_star (z : 0 < t) :
    insignia (rowStep^[t] baseRow) = insignia (rowStep^[t] (studs 0)) ∧
    tint (rowStep^[t] baseRow) - tint (rowStep^[t] (studs 0)) + dot 0 ∈ starSet := by
  obtain ⟨F,d,_,f,u,h⟩ := tiles_positive t z (Nat.lt_two_pow t)
  simp only [insignia,tint,baseRow,studs,row_advance,Nat.add_zero,sequenceOf,h,
    printBadge,bare]
  rcases u with ⟨a,b⟩|⟨i,a⟩
  · rw [a,b,f.colour _ _ (show (fibreLabel 0).1 = (pin 0).1 from rfl)]
    exact ⟨f.same _ _ rfl,Or.inl (sub_add_cancel _ _)⟩
  · rw [a,f.colour _ _ (show (pin i).1 = (pin 0).1 from rfl)]
    exact ⟨f.same _ _ rfl,Or.inr ⟨i,(sub_add_cancel _ _).symm⟩⟩

theorem fixed_star (b : travel rowStep p (studs 0) = studs 0) :
    insignia (travel rowStep p baseRow) = true ∧ tint (travel rowStep p baseRow) ∈ starSet := by
  let S : Set (RowState → RowState) :=
    {f | insignia (f baseRow) = insignia (f (studs 0)) ∧
      tint (f baseRow) - tint (f (studs 0)) + dot 0 ∈ starSet}
  have h : IsClosed S :=
    (isClosed_eq (insignia_cont.comp (continuous_apply baseRow))
      (insignia_cont.comp (continuous_apply (studs 0)))).inter
      (star_closed.preimage (((tint_cont.comp (continuous_apply baseRow)).sub
        (tint_cont.comp (continuous_apply (studs 0)))).add continuous_const))
  have e : travel rowStep p ∈ S := h.mem_of_tendsto (travel_limit _ p)
    (eventually_of_forall fun n => one_star n.property)
  change insignia _ = insignia _ ∧ tint _ - tint _ + dot 0 ∈ starSet at e
  rw [b,show tint (studs 0) = dot 0 from rfl,sub_add_cancel] at e
  exact e

theorem travel_section (e : p+p=p) : travel rowStep p baseRow ∈ range rowInit := by
  refine ⟨(travel rowStep p baseRow).val 0,Subtype.ext (funext fun i => ?_)⟩
  exact (multiple_row i (travel_power e (pow_pos (by decide : 0 < 2) _)
    rowStep baseRow)).symm
end
end Lens

#print axioms Lens.insignia_cont
#print axioms Lens.tint_cont
#print axioms Lens.star_closed
#print axioms Lens.one_star
#print axioms Lens.fixed_star
#print axioms Lens.travel_section
