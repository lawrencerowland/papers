import LastBlock
open Function Set
open scoped BigOperators Classical
noncomputable section
namespace FiniteSums
variable {I J K X Y : Type} [Fintype I] [Fintype J] [Fintype K]
variable [AddCommMonoid X] [AddCommMonoid Y]
variable {P : X → Prop} {r m n k : ℕ} {A B : Set ℕ} {δ ε : ℝ}
variable {f : I → X → ℤ} {G : Tests}
variable {N : Set (Set ℤ)} {D C : Set ℤ}

/- A simultaneous finite-rank return condition. The choice of s can
   depend on both the old parameters and the final-block coordinates.
   Rank and the smaller neighbourhood must be fixed beforehand. -/
def aligns (f : I → X → ℤ) (k : ℕ) (D C : Set ℤ) (m : ℕ) :=
  ∀ w : (Fin m → X) × Vec k, fs (traceNat C) w.2 →
    ∃ s : Finset (Fin m), s.Nonempty ∧ allIn D (togetherAt f k) (collapse s w)

theorem choose_rows (p : family f) (u : aligns f k D C m)
    (z : often (blockSums (piles (I:=Fin m) P) (A ∩ traceNat C) (allFolds f (Fin m)) k)) :
    often (fun v => blockSums P A f k v ∧ allIn D (togetherAt f k) v) := by
  let Good := fun s : Finset (Fin m) => fun w : (Fin m → X) × Vec k =>
    s.Nonempty ∧ blockSums (piles P) (A ∩ traceNat C) (allFolds f (Fin m)) k w ∧
    allIn D (togetherAt f k) (collapse s w)
  have v : often (fun w => ∃ s, Good s w) := by
    apply z.mono
    intro w a
    obtain ⟨s,b,d⟩ := u w (smaller_target (p.folds (Fin m)) a)
    exact ⟨s,b,a,d⟩
  obtain ⟨s,t⟩ := v.choose
  obtain ⟨_,b,_,_⟩ := t.has
  exact t.push (collapse s) (collapse.add s) (collapse.onto b)
    (fun _ h => ⟨collapse.keep h.1 h.2.1,h.2.2⟩)

theorem nil_restrict (a : Tower G) (h : everywhere G A) (c : traceNat C ∈ allTests G) :
    everywhere G (A ∩ traceNat C) := by
  obtain ⟨k,w⟩ := c
  intro r D t
  have up : ∀ j l : ℕ, j ≤ l → G j ⊆ G l := by
    intro j l e
    induction e with
    | refl => exact Subset.rfl
    | step _ ih => exact ih.trans (a.lift _)
  rw [inter_assoc]
  exact h (max k r) _ (a.inter _ _ (up k _ (le_max_left _ _) w) _ (up r _ (le_max_right _ _) t))

/- The nilmanifold theory, the correspondence system and the polynomial
   characteristic estimate are supplied externally. No closure assertion
   about polynomial solution sets occurs in the hypotheses. -/
structure PolynomialData (G : Tests) (N : Set (Set ℤ)) : Prop where
  base : Tower G
  trace : ∀ C ∈ N, traceNat C ∈ allTests G
  rank : ∀ (X I : Type) [AddCommMonoid X] [Fintype I], grid X →
    ∀ f : I → X → ℤ, family f → ∀ k : ℕ, ∀ D ∈ N,
      ∃ C ∈ N, ∃ m : ℕ, 0 < m ∧ aligns f k D C m
  model : ∀ (X I : Type) [AddCommMonoid X] [Fintype I], grid X →
    ∀ f : I → X → ℤ, family f → ∀ A : Set ℕ, plentiful A → Nonempty (PolyInput N A f)

theorem all_blocks (d : PolynomialData G N) (k : ℕ) (x : grid X) (p : manySums P)
    (h : everywhere G A) (b : family f) : often (blockSums P A f k) := by
  induction k generalizing X I A with
  | zero => exact block_zero p.often _ _
  | succ k ih =>
    obtain ⟨i,_⟩ := b.2
    letI : Nonempty I := ⟨i⟩
    obtain ⟨t⟩ := d.model _ _ (x.prod (grid.vec k)) _ (b.atSums k) A ((h 0).full d.base)
    apply block_next
    apply t.step
    intro D v
    obtain ⟨C,c,m,l,u⟩ := d.rank _ _ x _ b k D v
    letI : NeZero m := ⟨l.ne'⟩
    exact choose_rows b u (ih (grid.pi (Fin m) x) p.test
      (nil_restrict d.base h (d.trace C c)) (b.folds (Fin m)))


end FiniteSums

#print axioms FiniteSums.choose_rows
#print axioms FiniteSums.nil_restrict
#print axioms FiniteSums.all_blocks
