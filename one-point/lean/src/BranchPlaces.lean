import DialDisplays
import OneSideEntry
import EveryReading
import PlanImages
/-! Different readings use almost disjoint sets of even coordinates. Prescribing a whole branch still leaves a full independent tail along every other branch. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {n i j m k t : ℕ} {g h y z w : Hue} {D E : Shade}


def keyed (z : Hue) : Hue
  | 0 => 0
  | i+1 => z i

def absentKey : Hue := fun _ => 1

theorem keyed_cont : Continuous keyed := by
  refine continuous_pi ?_
  rintro (_|i)
  · exact continuous_const
  · exact continuous_apply i

theorem keyed_inj : Injective keyed := fun _ _ e => funext fun i => congrFun e (i+1)
theorem no_key (z : Hue) : keyed z ≠ absentKey := fun h => zero_ne_one (α:=Digit) (congrFun h 0)

def ticket (z : Hue) (k : ℕ) := Nat.pair k ((Fintype.equivFin (Chips k)) (take k z)).val
def placeOf (z : Hue) (k : ℕ) := 2*ticket z k+4
def placeLevel (i : ℕ) := ((i-4)/2).unpair.1

theorem place_level (z : Hue) (k : ℕ) : placeLevel (placeOf z k) = k := by
  rw [placeLevel,placeOf,show (2*ticket z k+4-4)/2 = ticket z k by omega,ticket,Nat.unpair_pair]

theorem place_high (z : Hue) (k : ℕ) : k+4 ≤ placeOf z k := by
  have b : k ≤ ticket z k := Nat.left_le_pair _ _
  unfold placeOf
  omega

theorem place_cont (k : ℕ) : Continuous (fun z => placeOf z k) := by
  let f := fun u : Chips k => 2 * Nat.pair k ((Fintype.equivFin (Chips k)) u).val + 4
  exact (show Continuous f from continuous_of_discreteTopology).comp (take_cont _)

theorem place_diff (d : y ≠ z) : ∃ n, ∀ k ≥ n, placeOf y k ≠ placeOf z k := by
  obtain ⟨i,b⟩ : ∃ i, y i ≠ z i := by
    by_contra! u
    exact d (funext u)
  refine ⟨i+1,fun k c e => b ?_⟩
  have h : ticket y k = ticket z k := by unfold placeOf at e;omega
  have t := congrArg (fun i => (Nat.unpair i).2) h
  simp only [ticket,Nat.unpair_pair] at t
  have q := (Fintype.equivFin (Chips k)).injective (Fin.ext t)
  exact (sees _).mp q i c

def locked (z : Hue) : Shade := {g | ∀ k, g (placeOf z k) = 1}

theorem locked_closed (z : Hue) : IsClosed (locked z) := by
  rw [show locked z = ⋂ k, {g : Hue | g (placeOf z k) = 1} from
    Set.ext fun g => by simp only [locked,mem_iInter,mem_setOf_eq]]
  exact isClosed_iInter fun k => isClosed_eq (continuous_apply _) continuous_const

def freeFace (z g : Hue) : Hue := fun i => if i < 2 then 0 else
  if placeOf z (placeLevel i) = i then 1 else g i

theorem face_in (z g : Hue) : freeFace z g ∈ rule₀ ∩ rule₁ := ⟨rfl,rfl⟩

theorem face_locked (z g : Hue) : freeFace z g ∈ locked z := by
  intro i
  have := place_high z i
  simp only [freeFace,if_neg (show ¬placeOf z i < 2 by omega),place_level,if_pos]

theorem face_param (g : Hue) : Continuous (fun z => freeFace z g) := by
  refine continuous_pi fun i => ?_
  by_cases b : i < 2
  · simp only [freeFace,if_pos b];exact continuous_const
  simp only [freeFace,if_neg b]
  exact (show Continuous (fun n : ℕ => if n=i then (1:Digit) else g i)
    from continuous_of_discreteTopology).comp (place_cont _)

theorem face_cont (z : Hue) : Continuous (freeFace z) := by
  refine continuous_pi fun i => ?_
  by_cases b : i < 2
  · simp only [freeFace,if_pos b];exact continuous_const
  by_cases d : placeOf z (placeLevel i) = i
  · simp only [freeFace,if_neg b,if_pos d];exact continuous_const
  · simp only [freeFace,if_neg b,if_neg d];exact continuous_apply _

theorem face_small (b : 2 ≤ i) (d : i < 4) (z g : Hue) : freeFace z g i = g i := by
  have := place_high z (placeLevel i)
  simp only [freeFace,if_neg (show ¬ i < 2 by omega),
    if_neg (show placeOf z (placeLevel i) ≠ i by omega)]

theorem face_other (g : Hue) (b : placeOf z k ≠ placeOf y k) :
    freeFace z g (placeOf y k) = g (placeOf y k) := by
  have := place_high y k
  simp only [freeFace,if_neg (show ¬ placeOf y k < 2 by omega),place_level,if_neg b]
end
end Lens

#print axioms Lens.keyed_cont
#print axioms Lens.keyed_inj
#print axioms Lens.no_key
#print axioms Lens.place_level
#print axioms Lens.place_high
#print axioms Lens.place_cont
#print axioms Lens.place_diff
#print axioms Lens.locked_closed
#print axioms Lens.face_in
#print axioms Lens.face_locked
#print axioms Lens.face_param
#print axioms Lens.face_cont
#print axioms Lens.face_small
#print axioms Lens.face_other
