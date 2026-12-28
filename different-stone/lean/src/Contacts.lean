import Faces
import Instrument

open Finset TheoremIV Bearer
namespace Contacts
variable {V W P A : Type} [Fintype V] [DecidableEq V]
    [Fintype P] [DecidableEq P]

def edges (t : V → P → V) (J : Finset P) (r : V) := J.image (t r)
def Miss (family : V → Finset V) (n : ℕ) :=
  ∀ B : Finset V, B.card < n → ∃ r, Disjoint B (family r)

/- A single menu class forces a hitting problem. Extra records, including
   a personal count vector, may be carried in q. All source names are
   external, and every row contains its own address in the chosen ports. -/
theorem extract (M : Model V W) (n : ℕ)
    (t : V → P → V) (J : Finset P) (self : ∀ r, r ∈ edges t J r)
    (q : V → W → A) (read : A → P → Bool) (colour : V → W → Bool)
    (physical : ∀ r w p, read (q r w) p = colour (t r p) w)
    (x : V) (v : W) (red : ∀ p ∈ J, read (q x v) p = true)
    (separates : ∀ p ∈ J, ∀ l ∈ J, p ≠ l →
      ∃ w, read (q x w) p ≠ read (q x w) l)
    (all : ∀ w, M.R v w) (stays : Flag M (Powered q) x v)
    (blue : ∀ B : Finset V, B.card < n → ∃ w, ∀ i ∈ B, colour i w = false) :
    ∃ H : Finset V,
      (∀ y ∈ H, y ∈ edges t J y ∧ (edges t J y).card = J.card) ∧
      ∀ B : Finset V, B.card < n → ∃ y ∈ H, Disjoint B (edges t J y) := by
  classical
  let H := univ.filter (fun y => Menu q y = Menu q x)
  refine ⟨H,?_,?_⟩
  · intro y hy
    have same : Menu q y = Menu q x := (mem_filter.mp hy).2
    refine ⟨self y,card_image_iff.mpr ?_⟩
    intro p hp l hl eq
    by_contra ne
    obtain ⟨w,diff⟩ := separates p hp l hl ne
    have mem : Menu q y (q x w) := by rw [same]; exact ⟨w,rfl⟩
    obtain ⟨u,hu⟩ := mem
    apply diff
    rw [←hu,physical,physical,eq]
  · intro B small
    obtain ⟨w,b⟩ := blue B small
    obtain ⟨y,_,matchQ⟩ := (direct _ _ _ _).mp stays w (all w)
    have same : Menu q y = Menu q x := congrArg Prod.fst matchQ
    have now : q y w = q x v := congrArg Prod.snd matchQ
    refine ⟨y,mem_filter.mpr ⟨mem_univ _,same⟩,disjoint_left.mpr ?_⟩
    intro i hi mem
    obtain ⟨p,hp,rfl⟩ := mem_image.mp mem
    have eq := b _ hi
    rw [←physical,now,red p hp] at eq
    cases eq

/- V is a finite collection of lamps. A word is the set of red ports.
   The pointed family is allowed to have repeated edges. -/
def shows (t : V → P → V) (X : Finset V) (r : V) (s : Finset P) :=
  ∀ p, t r p ∈ X ↔ p ∈ s

def fullEdge (t : V → P → V) (r : V) := edges t univ r
def good (t : V → P → V) (watch X : Finset V) :=
  (∃ x ∈ watch, x ∈ X) ∧ ∀ s, ∃ r, shows t X r s

noncomputable def allowed (t : V → P → V) (watch : Finset V) : Finset (Finset V) := by
  classical
  exact univ.filter (good t watch)

theorem allowed_iff (t : V → P → V) (watch X : Finset V) :
    X ∈ allowed t watch ↔ good t watch X := by
  simp [allowed]

theorem onRow (t : V → P → V) (r : V) (p : P) : t r p ∈ fullEdge t r :=
  mem_image_of_mem _ (mem_univ _)

theorem awayRows (t : V → P → V) (distinct : ∀ r, Function.Injective (t r))
    (hp : 0 < Fintype.card P) (m : ℕ) (hit : Miss (fullEdge t) m)
    (requirements : Finset (Finset P)) (blocked : Finset V)
    (space : blocked.card + Fintype.card P * requirements.card ≤ m) :
    ∃ B : Finset V, Disjoint blocked B ∧
      ∀ s ∈ requirements, ∃ r, Disjoint blocked (fullEdge t r) ∧ shows t B r s := by
  induction requirements using Finset.induction_on generalizing blocked with
  | empty => exact ⟨∅,by simp,by simp⟩
  | @insert s L notMem ih =>
    rw [card_insert_of_not_mem notMem,Nat.mul_add,Nat.mul_one] at space
    · have z0 := Nat.zero_le (Fintype.card P * L.card)
      obtain ⟨r,avoid⟩ := hit blocked (by omega)
      have bound : (fullEdge t r).card ≤ Fintype.card P := by
        simpa [fullEdge,edges] using (card_image_le (s:= (univ : Finset P)) (f:=t r))
      have size := card_union_le blocked (fullEdge t r)
      obtain ⟨B,dis,cover⟩ := ih (blocked ∪ fullEdge t r) (by omega)
      refine ⟨B ∪ s.image (t r),?_,?_⟩
      · rw [disjoint_union_right]
        exact ⟨(disjoint_union_left.mp dis).1,avoid.mono_right (image_subset_image (subset_univ _))⟩
      · intro w hw
        rcases mem_insert.mp hw with (rfl|hw)
        · refine ⟨r,avoid,fun p => ?_⟩
          have no := disjoint_left.mp (disjoint_union_left.mp dis).2 (onRow t r p)
          simp only [mem_union,no,false_or,mem_image]
          exact ⟨fun ⟨j,hj,e⟩ => distinct r e ▸ hj,fun h => ⟨p,h,rfl⟩⟩
        · obtain ⟨z,d,u⟩ := cover w hw
          obtain ⟨db,dz⟩ := disjoint_union_left.mp d
          refine ⟨z,db,fun p => ?_⟩
          have no : t z p ∉ s.image (t r) := fun h =>
            disjoint_right.mp dz (onRow t z p) (image_subset_image (subset_univ _) h)
          simp only [mem_union,no,or_false,u p]

theorem free (t : V → P → V) (distinct : ∀ r, Function.Injective (t r))
    (hp : 0 < Fintype.card P) (n : ℕ)
    (hit : Miss (fullEdge t) (n + Fintype.card P * 2^Fintype.card P))
    (watch : Finset V) (many : n ≤ watch.card) :
    Faces.Full (allowed t watch) n := by
  intro S small
  obtain ⟨x,hx,outside⟩ := not_subset.mp (show ¬watch ⊆ S from
      fun hs => (Nat.not_le.mpr (lt_of_lt_of_le small many)) (card_le_card hs))
  have size : (insert x S).card ≤ n := by rw [card_insert_of_not_mem outside]; omega
  obtain ⟨B,d,cover⟩ := awayRows t distinct hp _ hit univ (insert x S)
    (by rw [card_univ,Fintype.card_finset]; exact Nat.add_le_add_right size _)
  refine ⟨insert x B,disjoint_insert_right.mpr ⟨outside,(disjoint_insert_left.mp d).2⟩,?_⟩
  intro T hT
  apply (allowed_iff ..).mpr
  refine ⟨⟨x,hx,mem_union_left _ (mem_insert_self ..)⟩,?_⟩
  intro s
  obtain ⟨r,dr,word⟩ := cover s (mem_univ _)
  refine ⟨r,fun p => ?_⟩
  have notIn := disjoint_right.mp dr (onRow t r p)
  have ne : t r p ≠ x := fun e => notIn (mem_insert.mpr (.inl e))
  have no : t r p ∉ T := fun h => notIn (mem_insert.mpr (.inr (hT h)))
  simpa only [mem_insert,mem_union,ne,no,false_or,or_false] using word p


/- In this version of the converse, the entire linked table is positive
   exactly on the assignments satisfying good, and the loose table adds
   one copy of each extreme. Actual rows are supplied on both sides. -/
def extremes (X : Finset V) : ℤ := if X = ∅ ∨ X = univ then 1 else 0

theorem witnesses (t : V → P → V) (distinct : ∀ r, Function.Injective (t r))
    (hp : 0 < Fintype.card P) (n : ℕ)
    (hit : Miss (fullEdge t) (n + Fintype.card P * 2^Fintype.card P))
    (watch : Finset V) (many : n ≤ watch.card) (positive : 0 < n) :
    ∃ f g : Faces.Table V, (∀ X, 0 ≤ f X ∧ 0 ≤ g X) ∧
      (∃ X, 0 < f X ∧ 0 < g X) ∧
      (∀ X, 0 < f X ↔ good t watch X) ∧
      (∀ X, 0 < g X ↔ good t watch X ∨ X = ∅ ∨ X = univ) ∧
      (∀ r b : Finset V, r.card + b.card < n → Faces.Event f r b = Faces.Event g r b) ∧
      (∀ X, 0 < f X → ∃ j ∈ watch, j ∈ X) ∧ 0 < g ∅ := by
  have faces := free t distinct hp n hit watch many
  obtain ⟨f,g,pos,inside,outside,tallies⟩ := Faces.twoLists (allowed t watch) n faces
    extremes (fun X => by unfold extremes; split <;> omega)
  have linked : ∀ X, 0 < f X ↔ good t watch X := by
    intro X
    rw [←allowed_iff]
    exact ⟨fun h => Classical.byContradiction fun a => (lt_irrefl 0) (h.trans_eq (outside X a).1),
      fun h => (inside X h).1⟩
  have loose : ∀ X, 0 < g X ↔ good t watch X ∨ X = ∅ ∨ X = univ := by
    intro X
    by_cases h : X ∈ allowed t watch
    · exact iff_of_true (inside X h).2 (.inl ((allowed_iff ..).mp h))
    · rw [(outside X h).2,←allowed_iff]
      by_cases k : X = ∅ ∨ X = univ <;> simp only [extremes,h,false_or,k] <;> decide
  refine ⟨f,g,pos,?_,linked,loose,tallies,fun X p => ((linked X).mp p).1,
    (loose _).mpr (.inr (.inl rfl))⟩
  obtain ⟨B,_,h⟩ := faces ∅ (by simpa using positive)
  exact ⟨_,inside _ (h ∅ (Subset.refl _))⟩

end Contacts

#print axioms Contacts.extract
#print axioms Contacts.allowed_iff
#print axioms Contacts.onRow
#print axioms Contacts.awayRows
#print axioms Contacts.free
#print axioms Contacts.witnesses
