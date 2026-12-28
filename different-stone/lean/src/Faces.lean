import Weight
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Finset.Lattice
open Finset
open scoped BigOperators

/- Rows are their sets of red lamps. A face on S is completely free on S
   and otherwise fixed. All interpolation in this file is over the integers.
   No dimension or rank argument over the reals is used. -/
namespace Faces
variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Table (V : Type) := Finset V → ℤ

def Moment (f : Table V) (S : Finset V) :=
  ∑ X : Finset V, if S ⊆ X then f X else 0

def Carries (G : Finset (Finset V)) (f : Table V) :=
  ∀ X, X ∉ G → f X = 0

def Face (G : Finset (Finset V)) (S B : Finset V) :=
  Disjoint S B ∧ ∀ T ⊆ S, B ∪ T ∈ G

def Full (G : Finset (Finset V)) (n : ℕ) :=
  ∀ S : Finset V, S.card < n → ∃ B, Face G S B

theorem linear (f g : Table V) (a : ℤ) (S : Finset V) :
    Moment (fun X => f X + a * g X) S = Moment f S + a * Moment g S := by
  unfold Moment
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro X _
  split <;> simp

theorem delta (B S : Finset V) :
    Moment (fun X => if X = B then 1 else 0) S = if S ⊆ B then 1 else 0 := by
  unfold Moment
  rw [sum_eq_single B]
  · simp
  · intro X _ ne
    simp [ne]
  · simp

theorem step (i : V) (S B U : Finset V) (iB : i ∉ B) (iS : i ∉ S) :
    (if S ⊆ U ∧ U ⊆ insert i B ∪ S then (1:ℤ) else 0) +
    -1 * (if S ⊆ U ∧ U ⊆ B ∪ S then (1:ℤ) else 0) =
    if insert i S ⊆ U ∧ U ⊆ B ∪ insert i S then (1:ℤ) else 0 := by
  have eq : insert i B ∪ S = B ∪ insert i S := by ext; simp
  simp only [eq,insert_subset_iff]
  by_cases iU : i ∈ U
  · have h : ¬ U ⊆ B ∪ S := fun a => (show i ∉ B ∪ S by simp [iB,iS]) (a iU)
    simp only [h,iU, false_and,true_and, and_false, if_false, mul_zero, add_zero]
  · have h : U ⊆ B ∪ insert i S ↔ U ⊆ B ∪ S := by
      refine ⟨?_,fun a => a.trans (union_subset_union (Subset.refl _) (subset_insert ..))⟩
      intro a j h
      have ne : j ≠ i := by rintro rfl; exact iU h
      simpa [ne] using a h
    simp only [h,iU,false_and,if_false]
    split <;> simp

theorem faceDifference (G : Finset (Finset V)) (S B : Finset V) (h : Face G S B) :
    ∃ f : Table V, Carries G f ∧ ∀ U,
      Moment f U = if S ⊆ U ∧ U ⊆ B ∪ S then 1 else 0 := by
  induction S using Finset.induction_on generalizing B with
  | empty =>
    refine ⟨fun X => if X = B then 1 else 0,?_,fun U => ?_⟩
    · have bg : B ∈ G := by simpa using h.2 ∅ (Subset.refl _)
      intro X hX
      exact if_neg (by rintro rfl; contradiction)
    · simpa using delta B U
  | @insert i S hist ih =>
    have iB : i ∉ B := (disjoint_insert_left.mp h.1).1
    have d : Disjoint S B := (disjoint_insert_left.mp h.1).2
    have v : Face G S (insert i B) := by
      refine ⟨disjoint_insert_right.mpr ⟨hist,d⟩,?_⟩
      intro T ht
      have eq : insert i B ∪ T = B ∪ insert i T := by ext; simp
      rw [eq]
      exact h.2 _ (insert_subset_insert i ht)
    obtain ⟨p,hp,sp⟩ := ih _ v
    obtain ⟨q,hq,sq⟩ := ih B ⟨d,fun T hT => h.2 T (hT.trans (subset_insert ..))⟩
    refine ⟨fun X => p X + (-1) * q X,?_,?_⟩
    · intro X nx
      simp [hp X nx,hq X nx]
    · intro U
      rw [linear,sp,sq]
      exact step i S B U iB hist

theorem fitFamily (G : Finset (Finset V)) (n : ℕ) (h : Full G n)
    (goal : Table V) (F : Finset (Finset V)) (small : ∀ S ∈ F, S.card < n) :
    ∃ f : Table V, Carries G f ∧ ∀ U ∈ F, Moment f U = goal U := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl | ne
    · exact ⟨fun _ => 0,fun _ _ => rfl,by simp⟩
    obtain ⟨S,hS,maximum⟩ := exists_max_image F Finset.card ne
    obtain ⟨B,face⟩ := h S (small S hS)
    obtain ⟨p,hp,d⟩ := faceDifference G S B face
    obtain ⟨q,hq,fit⟩ := ih _ (erase_ssubset hS) (fun U a => small U (mem_of_mem_erase a))
    refine ⟨fun X => q X + (goal S - Moment q S) * p X,?_,?_⟩
    · intro X nx
      simp [hp X nx,hq X nx]
    · intro U uF
      rw [linear,d]
      by_cases he : U = S
      · subst U
        have sub : S ⊆ B ∪ S := subset_union_right _ _
        simp [sub]
      · have no : ¬ S ⊆ U := fun hs => he (eq_of_subset_of_card_le hs (maximum U uF)).symm
        simp [no,fit U (mem_erase.mpr ⟨he,uF⟩)]

theorem interpolate (G : Finset (Finset V)) (n : ℕ) (h : Full G n) (goal : Table V) :
    ∃ f : Table V, Carries G f ∧ ∀ U : Finset V, U.card < n → Moment f U = goal U := by
  obtain ⟨f,support,hit⟩ := fitFamily G n h goal (univ.filter (fun X => X.card < n))
    (fun _ hu => (mem_filter.mp hu).2)
  exact ⟨f,support,fun U hu => hit U (mem_filter.mpr ⟨mem_univ _,hu⟩)⟩


/- Counts of arbitrary mixed red-blue observations follow by subtraction. -/
def Event (f : Table V) (red blue : Finset V) :=
  ∑ X : Finset V, if red ⊆ X ∧ Disjoint blue X then f X else 0

theorem eventSplit (f : Table V) (r b : Finset V) (i : V) :
    Event f r (insert i b) = Event f r b - Event f (insert i r) b := by
  unfold Event
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro X _
  simp only [insert_subset_iff,disjoint_insert_left]
  by_cases hi : i ∈ X <;> simp [hi]

theorem allEvents {n : ℕ} (f g : Table V)
    (mom : ∀ S : Finset V, S.card < n → Moment f S = Moment g S)
    (r b : Finset V) (lt : r.card + b.card < n) : Event f r b = Event g r b := by
  induction b using Finset.induction_on generalizing r with
  | empty => simpa [Moment,Event] using mom r (by simpa using lt)
  | @insert i b h ih =>
    have : (insert i r).card ≤ r.card + 1 := card_insert_le ..
    rw [card_insert_of_not_mem h] at lt
    rw [eventSplit,eventSplit,ih r (by omega),ih (insert i r) (by omega)]

theorem linearAdd (f g : Table V) (S : Finset V) :
    Moment (fun X => f X + g X) S = Moment f S + Moment g S := by
  simpa using linear f g 1 S

/- Add a row of each prescribed exception multiset on exactly one side.
   The two tables can have a prescribed arbitrarily large lower bound on
   every row of G. The filler below need only be nonnegative. -/
theorem twoLists (G : Finset (Finset V)) (n : ℕ) (h : Full G n)
    (extra : Table V) (pos : ∀ X, 0 ≤ extra X) :
    ∃ f g : Table V, (∀ X, 0 ≤ f X ∧ 0 ≤ g X) ∧
      (∀ X ∈ G, 0 < f X ∧ 0 < g X) ∧
      (∀ X, X ∉ G → f X = 0 ∧ g X = extra X) ∧
      ∀ r b : Finset V, r.card + b.card < n → Event f r b = Event g r b := by
  obtain ⟨p,supp,law⟩ := interpolate G n h (Moment extra)
  let pad : Table V := fun X => if X ∈ G then 1 + max 0 (-p X) else 0
  let f : Table V := fun X => p X + pad X
  let g : Table V := fun X => extra X + pad X
  have inG : ∀ X ∈ G, 0 < f X ∧ 0 < g X := by
    intro X hx
    have := pos X
    simp only [f,g,pad,if_pos hx]
    omega
  have outG : ∀ X, X ∉ G → f X = 0 ∧ g X = extra X := by
    intro X hx
    simp [f,g,pad,hx,supp X hx]
  refine ⟨f,g,?_,inG,outG,allEvents f g ?_⟩
  · intro X
    by_cases hx : X ∈ G
    · exact ⟨(inG X hx).1.le,(inG X hx).2.le⟩
    · rw [(outG X hx).1, (outG X hx).2]
      exact ⟨le_rfl,pos X⟩
  · intro S hs
    exact (linearAdd p pad S).trans ((congrArg (fun z => z + Moment pad S) (law S hs)).trans (linearAdd extra pad S).symm)

end Faces

#print axioms Faces.linear
#print axioms Faces.delta
#print axioms Faces.step
#print axioms Faces.faceDifference
#print axioms Faces.fitFamily
#print axioms Faces.interpolate
#print axioms Faces.eventSplit
#print axioms Faces.allEvents
#print axioms Faces.linearAdd
#print axioms Faces.twoLists
