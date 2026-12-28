import PolynomialInput
open Function Set
open scoped BigOperators Classical
noncomputable section
namespace FiniteSums
variable {I J K X Y : Type} [Fintype I] [Fintype J] [Fintype K]
variable [AddCommMonoid X] [AddCommMonoid Y]
variable {P Q : X → Prop} {r m n k : ℕ} {A B : Set ℕ} {δ ε : ℝ}
variable {p q : X → ℤ} {f : I → X → ℤ} {G : Tests}
variable {N : Set (Set ℤ)} {D C : Set ℤ}

def atOffsets (A : Set ℕ) (f : I → X → ℤ) (x : X) :=
  {n : ℕ | ∀ i, readAt A ((n:ℤ) + f i x)}

def blockSums (P : X → Prop) (A : Set ℕ) (f : I → X → ℤ) (k : ℕ)
    (w : X × Vec k) := P w.1 ∧ fs (atOffsets A f w.1) w.2

theorem block_zero (p : often P) (A : Set ℕ) (f : I → X → ℤ) :
    often (blockSums P A f 0) := by
  apply p.push (fun x => (x,(0 : Vec 0))) (fun _ _ => Prod.ext rfl (zero_add _).symm)
  · exact fun v => ⟨v.1,Prod.ext rfl (Subsingleton.elim _ _)⟩
  exact fun x z => ⟨z,fun e h => False.elim (h (Subsingleton.elim _ _))⟩

theorem put_add (v w : Vec k) (x y : ℕ) :
    put (x+y) (v+w) = put x v + put y w := by
  funext j
  cases j using Fin.cases <;> simp only [Pi.add_apply,first,later]

theorem block_next
    (u : often (extendBy (blockSums P A f k) A (togetherAt f k))) :
    often (blockSums P A f (k+1)) := by
  apply u.push (fun w => (w.1.1,put w.2 w.1.2)) (fun x y => Prod.ext rfl (put_add _ _ _ _))
  · exact fun v => ⟨((v.1,rest v.2),v.2 0),Prod.ext rfl (complete _)⟩
  rintro ⟨⟨x,v⟩,b⟩ ⟨⟨p,h⟩,t⟩
  refine ⟨p,fs_more _ _ |>.mpr ⟨h,?_⟩⟩
  intro e i
  change readAt A (((b + total v e : ℕ):ℤ) + f i x)
  simpa only [Nat.cast_add,togetherAt,add_assoc] using t (i,e)

def traceNat (D : Set ℤ) := {n : ℕ | (n:ℤ) ∈ D}

theorem smaller_target {v : X} {z : Vec k} (a : family f)
    (h : blockSums P (A ∩ traceNat C) f k (v,z)) : fs (traceNat C) z := by
  obtain ⟨i,t⟩ := a.2
  intro e p
  have b : readAt (A ∩ traceNat C) ((total z e : ℤ) + f i v) := h.2 e p i
  rw [t,add_zero,readAt.cast] at b
  exact b.2

def collapse (s : Finset J) (x : (J → X) × Vec k) : X × Vec k :=
  (∑ i ∈ s, x.1 i,x.2)

theorem collapse.add (s : Finset J) (x y : (J → X) × Vec k) :
    collapse s (x+y) = collapse s x + collapse s y := by
  simp only [collapse,Prod.fst_add,Prod.snd_add,Pi.add_apply,Finset.sum_add_distrib,Prod.mk_add_mk]

theorem collapse.onto {s : Finset J} (d : s.Nonempty) :
    Surjective (collapse (k:=k) (X:=X) s) := by
  intro w
  obtain ⟨t,h⟩ := fold_onto d w.1
  exact ⟨(t,w.2),Prod.ext h rfl⟩

theorem collapse.keep {s : Finset J} (d : s.Nonempty) {x : (J → X) × Vec k}
    (b : blockSums (piles P) (A ∩ B) (allFolds f J) k x) :
    blockSums P A f k (collapse s x) :=
  ⟨b.1 s d,fun e p i => readAt.reduce (b.2 e p (i,s))⟩


end FiniteSums

#print axioms FiniteSums.block_zero
#print axioms FiniteSums.put_add
#print axioms FiniteSums.block_next
#print axioms FiniteSums.smaller_target
#print axioms FiniteSums.collapse.add
#print axioms FiniteSums.collapse.onto
#print axioms FiniteSums.collapse.keep
