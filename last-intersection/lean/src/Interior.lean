import FamiliesOfSets
open Set Function
namespace Feedback
variable {G : Type*} [AddSemigroup G]
variable {L H K : Set (Set G)} {A B R E D U V : Set G}

/- The finite sets may be empty. In that case the interior is R.
   This is what supplies the unshifted factor in the last step. -/
def interior (R E : Set G) := {t | t ∈ R ∧ ∀ e ∈ E, e+t ∈ R}

def rich (L : Set (Set G)) (R : Set G) :=
  ∀ E : Set G, E.Finite → E ⊆ R → interior R E ∈ L

def generated (L : Set (Set G)) := {Y | ∃ R ⊆ Y, rich L R}

structure Conditions (L : Set (Set G)) : Prop where
  ascent : up L
  positive : ∀ A ∈ L, A.Nonempty
  lift : ∀ (A : Set G) (n : G), lag A n ∈ L → A ∈ L

theorem rich_base (c : Conditions L) (p : rich L R) : R ∈ L :=
  c.ascent (p ∅ finite_empty (empty_subset _)) (fun _ h => h.1)

theorem generated_up (L : Set (Set G)) : up (generated L) := by
  rintro _ _ ⟨Z,d,p⟩ v
  exact ⟨Z,d.trans v,p⟩

theorem includes (c : Conditions L) (p : A ∈ generated L) : A ∈ L := by
  obtain ⟨R,d,a⟩ := p
  exact c.ascent (rich_base c a) d

theorem interior_rich (c : Conditions L) (p : rich L R) (g : E.Finite) (b : E ⊆ R) :
    rich L (interior R E) := by
  intro K m v
  let X := (fun z : G × G => z.1+z.2) '' (E ×ˢ K)
  have f : X.Finite := (g.prod m).image _
  have u : X ⊆ R := by
    rintro _ ⟨⟨i,j⟩,⟨h,r⟩,rfl⟩
    exact (v r).2 i h
  have h : E ∪ (K ∪ X) ⊆ R :=
    union_subset b (union_subset (fun _ y => (v y).1) u)
  refine c.ascent (p _ (g.union (m.union f)) h) (fun t q => ?_)
  refine ⟨⟨q.1,fun e d => q.2 e (Or.inl d)⟩,fun k y =>
    ⟨q.2 k (Or.inr (Or.inl y)),fun e d => ?_⟩⟩
  rw [← add_assoc]
  exact q.2 _ (Or.inr (Or.inr ⟨(e,k),⟨d,y⟩,rfl⟩))

theorem delay (c : Conditions L) (p : rich L R) (d : R ⊆ B) {n : G} (e : n ∈ R) :
    lag B n ∈ generated L := by
  have l : ({n} : Set G) ⊆ R := singleton_subset_iff.mpr e
  exact ⟨interior R {n},fun _ h => d (h.2 n (mem_singleton _)),
    interior_rich c p (finite_singleton n) l⟩

theorem lower (c : Conditions L) (d : test (preserves (generated L)) A ∈ preserves (generated L))
    (p : B ∈ generated L) : A ∩ B ∈ L := by
  obtain ⟨R,g,r⟩ := d B p
  obtain ⟨n,e⟩ := c.positive _ (rich_base c r)
  have z : lag A n ∈ preserves (generated L) := (g e).1
  have y := delay c r (B:=B) (fun _ h => (g h).2) e
  exact c.lift _ n (includes c (z _ y))

theorem attach (p : B ∈ H) (g : E.Finite) (e : ∀ i ∈ E, lag A i ∈ preserves H) :
    {t | t ∈ B ∧ ∀ i ∈ E, i+t ∈ A} ∈ H := by
  revert e
  refine Set.Finite.induction_on g ?_ ?_
  · intro _
    have : {t | t ∈ B ∧ ∀ i ∈ (∅ : Set G), i+t ∈ A} = B := by ext;simp
    rw [this]
    exact p
  · intro i K _ _ ih e
    have u := ih (fun j h => e j (mem_insert_of_mem _ h))
    have y := e i (mem_insert ..) _ u
    have h : {t | t ∈ B ∧ ∀ j ∈ insert i K, j+t ∈ A} =
        lag A i ∩ {t | t ∈ B ∧ ∀ j ∈ K, j+t ∈ A} := by
      ext t
      simp only [mem_setOf_eq,forall_mem_insert,mem_inter_iff,lag]
      exact ⟨fun z => ⟨z.2.1,z.1,z.2.2⟩,fun z => ⟨z.2.1,z.1,z.2.2⟩⟩
    rw [h]
    exact y

end Feedback

#print axioms Feedback.rich_base
#print axioms Feedback.generated_up
#print axioms Feedback.includes
#print axioms Feedback.interior_rich
#print axioms Feedback.delay
#print axioms Feedback.lower
#print axioms Feedback.attach
