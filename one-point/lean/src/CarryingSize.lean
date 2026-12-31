import ChoiceCarrier
import AllPrograms
import ReturnFibre
/-! Any colour in every successful challenge is compulsory in every carrying set. If no bank entry succeeds, each carrier maps onto the full Cantor space. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]

def works (A : Bank) (K : Set State) :=
  K ⊆ lamp ∧ Chorus.carries step (start A) K

def finiteTest {X : Type} [TopologicalSpace X] (T : X → X) (x : X) (L : Set X) (n : ℕ) :=
  ∃ y : Fin (n+1) → X, range y ⊆ L ∧ Chorus.carries T x (range y)

theorem some_carrier (A : Bank) : ∃ K, works A K := by
  apply (Chorus.target (x:=start A) step_cont lamp_clopen).mp
  rw [fixed A allGraph];exact lit_days

theorem exclude {D : Shade} (w : IsClosed D) (q : x ∉ D) :
    ∃ V : Shade, IsClopen V ∧ D ⊆ V ∧ x ∉ V := by
  obtain ⟨U,⟨y,n,rfl⟩,e,b⟩ := (PiNat.isTopologicalBasis_cylinders (fun _ => Digit)).mem_nhds_iff.mp
    (w.isOpen_compl.mem_nhds q)
  let V := {z | take n z = take n y}
  have a : IsClopen V := ⟨isClosed_singleton.preimage (take_cont n),
    (isOpen_discrete ({take n y} : Set (Chips n))).preimage (take_cont n)⟩
  refine ⟨Vᶜ,a.compl,fun t d s => ?_,fun f => f ((sees _).mpr e)⟩
  exact b ((sees _).mp s) d

theorem must_see {K : Set State} (w : works A K)
    (h : ∀ i, HasClique (A i) → x ∈ challenge i) : x ∈ display '' K := by
  by_contra f
  obtain ⟨V,o,l,e⟩ := exclude (w.2.1.isCompact.image display_cont).isClosed f
  have v : yes A V := Chorus.enough step_cont (filter_open o.2)
    ⟨K,fun y a => ⟨w.1 a,l (mem_image_of_mem _ a)⟩,w.2⟩
  obtain ⟨i,g,d⟩ := any_challenge o (fun b => e (b.symm ▸ mem_univ x)) v
  exact e (d (h i g))

theorem every_hue {K : Set State} (w : works A K) (h : ∀ i, ¬HasClique (A i)) :
    Surjective (fun y : K => display y.val) := by
  intro x
  obtain ⟨y,b,r⟩ := must_see (x:=x) w (fun i c => (h i c).elim)
  exact ⟨⟨y,b⟩,r⟩

theorem realised_size (q : HasClique (A (key n))) : finiteTest step (start A) lamp n := by
  obtain ⟨s,h⟩ := code_exists q
  have e : dot 0 ∈ challenge (key n) := by rw [indexed];exact has_spots _
  have t := carry h e
  rw [indexed,spots,←range_comp] at t
  refine ⟨_,?_,t⟩
  rintro _ ⟨a,rfl⟩
  exact bright _ _ _ _

theorem too_many {y : Fin (n+1) → State}
    (q : ∀ i : Fin (n+2), dot i.val ∈ display '' range y) : False := by
  have b (i : Fin (n+2)) : ∃ j, display (y j) = dot i.val := by
    obtain ⟨_,⟨j,rfl⟩,l⟩ := q i
    exact ⟨j,l⟩
  choose f e using b
  have v : Injective f := fun i j h =>
    Fin.ext (dot_inj ((e i).symm.trans ((congrArg (display ∘ y) h).trans (e j))))
  have l := Fintype.card_le_of_injective f v
  simp only [Fintype.card_fin] at l
  omega

end
end Lens

#print axioms Lens.some_carrier
#print axioms Lens.exclude
#print axioms Lens.must_see
#print axioms Lens.every_hue
#print axioms Lens.realised_size
#print axioms Lens.too_many
