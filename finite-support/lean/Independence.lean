import Boundary

/- Crossed cases in one semantics. Both have symmetry, individual identity
   and all the binary-system laws, including the positivity of NE. -/
namespace Boundary
open TheoremIV Restricted Possibility

-- One world. The free ultrafilter is on the individuals, as in
-- Benzmüller's Th4Underivability.thy (2608.07578v4).
def fixed (U : Free) : Model Nat Unit where
  R _ _ := True
  E _ _ := True
  P Y _ := U.large (fun x => Y x ())

def allProps (_ : Property Nat Unit) := True

theorem fixed_laws (U : Free) : Laws (fixed U) allProps where
  neg _ _ := trivial
  meet _ _ _ _ := trivial
  absence _ _ := trivial
  g := trivial
  ne := trivial
  ax1 _ _ _ _ _ a b := U.meet a b
  ax2a _ Y _ := (U.neg (fun x => Y x ())).symm
  ax2b _ _ _ a _ _ := a
  ax3 _ := U.up (U.tail 0) fun x _ X _ e v _ => by
    cases v
    exact ⟨x,trivial,e.1⟩
  ax4 _ _ _ _ _ p h := U.up p fun x => h () trivial x trivial

theorem fixed_fails (U : Free) : ¬ There (fixed U) allProps () := by
  rintro ⟨⟨⟩,_,x,_,g⟩
  exact Nat.not_succ_le_self x (g (fun y _ => x+1 ≤ y) trivial (U.tail (x+1)))

theorem many_people :
    ∃ M : Model Nat Unit, Laws M allProps ∧ B M ∧ Names allProps ∧
      Live M allProps () ∧ ¬ SmallPositive M allProps () ∧ ¬ There M allProps () := by
  obtain ⟨U⟩ := free_exists
  have names : Names allProps := fun _ => trivial
  have sym : B (fixed U) := fun _ _ _ => trivial
  have live := (live_iff _ _ (fixed_laws U) names ()).mpr
    (fun _ _ h v _ => by cases v; exact h)
  exact ⟨_,fixed_laws U,sym,names,live,
    fun p => fixed_fails U ((exact_test _ _ (fixed_laws U) sym names ()).mpr ⟨p,live⟩),
    fixed_fails U⟩

open Cylinders

theorem many_worlds :
    Laws scene allows ∧ B scene ∧ Names allows ∧ LocallyFinite scene ∧
    ∀ w, SmallPositive scene allows w ∧ ¬ Live scene allows w ∧
      ¬ Stable scene allows w ∧ ¬ There scene allows w := by
  have names : Names allows := fun _ => ⟨0,fun _ _ _ => Iff.rfl⟩
  have sym := restricted_example.2.1
  have fin := restricted_example.2.2.1
  refine ⟨laws,sym,names,fin,?_⟩
  intro w
  have no : ¬ There scene allows w := restricted_example.2.2.2 w
  have nc : ¬ Stable scene allows w := fun c =>
    no ((local_collapse _ _ laws sym w (fin w)).mpr c)
  exact ⟨(finite_extension _ _ names w).mp (short_of_finite _ _ laws w (fin w)),
    fun h => nc (stable_of_live _ _ w h),nc,no⟩

end Boundary

#print axioms Boundary.many_people
#print axioms Boundary.many_worlds
