import ChooseRows
open Function Set
open scoped BigOperators Classical
noncomputable section
namespace FiniteSums
variable {I J K X Y : Type} [Fintype I] [Fintype J] [Fintype K]
variable [AddCommMonoid X] [AddCommMonoid Y]
variable {P Q : X → Prop} {r m n k : ℕ} {A B : Set ℕ} {δ ε : ℝ}
variable {p q : X → ℤ} {f : I → X → ℤ} {G : Tests}
variable {N : Set (Set ℤ)} {D C : Set ℤ}

def paired (x : (I → X) × (I → ℕ)) (i : I) := (x.1 i,x.2 i)

theorem paired.sum (x : (I → X) × (I → ℕ)) (s : Finset I) :
    ∑ i ∈ s, paired x i = (∑ i ∈ s, x.1 i, ∑ i ∈ s, x.2 i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | @insert i s d ih =>
    rw [Finset.sum_insert d,Finset.sum_insert d,Finset.sum_insert d,ih]
    rfl

theorem many_offsets (d : PolynomialData G N) (x : grid X) (p : manySums P)
    (h : everywhere G A) (b : family f) :
    manySums (extendBy P A f) := by
  apply manySums.mk
  intro r t
  letI : NeZero r := ⟨t.ne'⟩
  have z := all_blocks d r (grid.pi (Fin r) x) p.test h (b.folds (Fin r))
  apply z.push paired (fun _ _ => rfl)
  · exact fun w => ⟨(fun i => (w i).1,fun i => (w i).2),rfl⟩
  intro w u s n
  rw [paired.sum]
  have y := pile_pick.mpr u.2 s n
  exact ⟨u.1 s n,fun i => y (i,s)⟩

theorem closure (d : PolynomialData G N) (l : allTests G ⊆ IPtests) (x : grid X)
    (p : manySums P) (h : abundant A) (b : family f) :
    manySums (extendBy P A f) :=
  many_offsets d x p ((all_orders d.base l).mp h) b

theorem scalar_closure (d : PolynomialData G N) (l : allTests G ⊆ IPtests)
    {f : I → ℕ → ℤ} (p : abundant B) (h : abundant A) (b : family f) :
    manySums (fun v : ℕ × ℕ => v.1 ∈ B ∧ ∀ i, readAt A ((v.2:ℤ) + f i v.1)) :=
  closure d l grid.nat (manySums_nat.mpr p) h b


end FiniteSums

#print axioms FiniteSums.paired.sum
#print axioms FiniteSums.many_offsets
#print axioms FiniteSums.closure
#print axioms FiniteSums.scalar_closure
