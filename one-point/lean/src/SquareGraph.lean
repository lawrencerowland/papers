import AlbumCode
/-! Code an arbitrary analytic relation with sequences of colours. Each branch records larger and larger squares of a whole output sequence. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {q : P} {j₀ : P → Baire} {S : Set (P × Album)}
variable {C : ClosedInput} {o y₀ : Baire} {J : Set ℕ} {H : Album}

def packed (y : Baire) (H : Album) := ∀ n, (y n).unpair.1 = number n H
def tailCode (y : Baire) : Baire := fun n => (y n).unpair.2

theorem number_cont (n : ℕ) : Continuous (number n) := by
  have c : Continuous (table n) := continuous_pi fun i => (take_cont _).comp (continuous_apply _)
  have v : Continuous (fun t : Table n => (Fintype.equivFin (Table n) t).val) :=
    continuous_of_discreteTopology
  exact v.comp c

theorem tail_cont : Continuous tailCode := continuous_pi fun n =>
  (show Continuous (fun i : ℕ => i.unpair.2) from continuous_of_discreteTopology).comp (continuous_apply n)

def depicts (C : ClosedInput) (j₀ : P → Baire) (S : Set (P × Album)) :=
  (∀ x y, (j₀ x,y) ∈ C → ∃ H, (x,H) ∈ S ∧ packed y H) ∧
  ∀ x H, (x,H) ∈ S → ∃ y, (j₀ x,y) ∈ C ∧ packed y H

theorem depict (v : Continuous j₀) (w : Injective j₀) (a : AnalyticSet S) :
    ∃ C : ClosedInput, IsClosed C ∧ depicts C j₀ S := by
  rw [AnalyticSet] at a
  rcases a with rfl|⟨f,c,rfl⟩
  · exact ⟨∅,isClosed_empty,fun _ _ e => e.elim,fun _ _ e => e.elim⟩
  let D : ClosedInput := {p | j₀ (f (tailCode p.2)).1 = p.1} ∩
    ⋂ n : ℕ, {p | (p.2 n).unpair.1 = number n (f (tailCode p.2)).2}
  have u : Continuous (fun p : Baire × Baire => f (tailCode p.2)) :=
    c.comp (tail_cont.comp continuous_snd)
  refine ⟨D,(isClosed_eq (v.comp u.fst) continuous_fst).inter (isClosed_iInter fun n => ?_),?_,?_⟩
  · have l : Continuous (fun i : ℕ => i.unpair.1) := continuous_of_discreteTopology
    exact isClosed_eq (l.comp ((continuous_apply n).comp continuous_snd)) ((number_cont n).comp u.snd)
  · rintro x y ⟨l,b⟩
    exact ⟨_,⟨tailCode y,Prod.ext (w l) rfl⟩,fun n => mem_iInter.mp b n⟩
  · rintro x H ⟨b,e⟩
    obtain rfl : x = (f b).1 := (congrArg Prod.fst e).symm
    obtain rfl : H = (f b).2 := (congrArg Prod.snd e).symm
    let y := fun n => Nat.pair (number n (f b).2) (b n)
    have r : tailCode y = b := by ext n;simp [tailCode,y]
    have d : packed y (f b).2 := by intro n;simp [y]
    refine ⟨y,⟨?_,mem_iInter.mpr fun n => ?_⟩,d⟩
    · change j₀ (f (tailCode y)).1 = _
      rw [r]
    · change (y n).unpair.1 = number n (f (tailCode y)).2
      rw [r,d n]
end
end Lens

#print axioms Lens.number_cont
#print axioms Lens.tail_cont
#print axioms Lens.depict
