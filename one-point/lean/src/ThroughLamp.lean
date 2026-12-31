import FromPaths
import KeepGoing
import LensLabels
/-! Both directions, against arbitrary compact metric witnesses. A yes for a proper chart entails an actual infinite clique in a named subchart. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]
variable {W : Dates} {R : ℕ → Set (Chips n)}
variable {C : Finset (Chips n)} {d : Chips n}

theorem any_challenge (o : IsClopen V) (q : V ≠ univ) (e : yes A V) :
    ∃ i, HasClique (A i) ∧ challenge i ⊆ V := by
  obtain ⟨n,l⟩ := resolution o
  obtain ⟨W,h⟩ := support e n
  obtain ⟨C,b,u,f,w⟩ := most h
  have p' := (root h w).1
  rcases u with ⟨c,B,s,z⟩
  change c = true at p'
  subst c
  change ∀ t ∈ W, compatible _ (lit B s z) _ _ t at w
  have d : take n '' V ≠ univ := fun g => q (eq_univ_of_forall fun _ => return_from l
    (by rw [g];exact mem_univ _))
  obtain rfl := agree_bank h w b d
  obtain ⟨i,v⟩ := keep_choosing h w
  exact ⟨i,⟨_,v.2⟩,fun y a => return_from l (requires_chart h w b v.1 (mem_image_of_mem _ a))⟩

theorem any_witness (o : IsClopen V) (q : V ≠ univ) (e : yes A V) :
    ∃ i, HasClique (A i) ∧ ask i ⊆ V := by
  obtain ⟨i,h,a⟩ := any_challenge o q e
  exact ⟨i,h,(included i).trans a⟩

theorem subset_yes (h : yes A V) (d : V ⊆ U) : yes A U := by
  obtain ⟨Y,t,c,m,T,r,g,x,Z,o,e,v⟩ := h
  refine ⟨Y,t,c,m,T,r,g,x,Z,o,e,fun i p' w => ?_⟩
  obtain ⟨a,b,s⟩ := (entry _ _ _).mp (v i p' w)
  exact (entry _ _ _).mpr ⟨a,b,d s⟩

def allGraph : Bank := fun _ _ _ => true
def calendar := Diary step (start allGraph) lamp

theorem common (A : Bank) : diary A univ = calendar := by
  have e : filterBy univ = lamp := by ext x;simp [filterBy]
  rw [diary,e]
  exact fixed _ _

theorem lit_days : calendar ∈ central := by
  obtain ⟨i,e⟩ := named isClopen_univ
  have h : HasClique (allGraph i) :=
    ⟨univ,fun n => ⟨n,mem_univ _,le_rfl⟩,fun _ _ _ _ _ => rfl⟩
  have w := clique_works (by rw [e];exact univ_nonempty) h
  rwa [yes,e,common] at w

def legitimate (A : Bank) := ∀ i, HasClique (A i) → (ask i).Nonempty

theorem through (a : legitimate A) (o : IsClopen V) :
    yes A V ↔ V = univ ∨ ∃ i, HasClique (A i) ∧ ask i ⊆ V := by
  constructor
  · exact fun h => or_iff_not_imp_left.mpr fun d => any_witness o d h
  · rintro (rfl|⟨i,h,b⟩)
    · rw [yes,common];exact lit_days
    · exact subset_yes (clique_works (a i h) h) b

end
end Lens

#print axioms Lens.any_challenge
#print axioms Lens.any_witness
#print axioms Lens.subset_yes
#print axioms Lens.common
#print axioms Lens.lit_days
#print axioms Lens.through
