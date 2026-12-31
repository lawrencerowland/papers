import DensityRuns
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice

/-! Continuum many almost disjoint pieces keep the original gap bound. -/
namespace Joint
open Set Classical
noncomputable section
variable {A : Dates} {h : ℕ}

theorem many_bits : ¬(univ : Set Bits).Countable := by
  intro w
  obtain ⟨f,v⟩ := w.exists_eq_range ⟨fun _ => true,mem_univ _⟩
  let g := fun n => !(f n n)
  obtain ⟨i,t⟩ := (show g ∈ range f by rw [← v];exact mem_univ _)
  have y : f i i = !(f i i) := congrFun t i
  cases e : f i i <;> simp [e] at y

def address (x : Bits) (n : ℕ) :=
  Nat.pair n (Encodable.encode (fun i : Fin n => x i.val))

theorem level (x : Bits) (n : ℕ) : n ≤ address x n := Nat.left_le_pair _ _

theorem distinct {x y : Bits} {m n i : ℕ} (h : address x m = address y n)
    (d : x i ≠ y i) : m ≤ i := by
  have e := congrArg Nat.unpair h
  simp only [address,Nat.unpair_pair] at e
  have t : m = n := congrArg Prod.fst e
  subst n
  by_contra! g
  have r : (fun j : Fin m => x j.val) = (fun j : Fin m => y j.val) :=
    Encodable.encode_injective (congrArg Prod.snd e)
  exact d (congrFun r ⟨i,g⟩)

theorem allocate (p : Frequent A h) :
    ∃ f : ℕ → ℕ, (∀ n, Run A h (f n) n) ∧ (∀ n, f n+n+h < f (n+1)) := by
  choose g b e using p
  let f := Nat.rec (motive:=fun _ => ℕ) (g 0 0) (fun i t => g (t+i+h+1) (i+1))
  refine ⟨f,?_,fun i => b (f i+i+h+1) (i+1)⟩
  rintro (_|n)
  · exact e 0 0
  · exact e (f n+n+h+1) (n+1)

def sliver (A : Dates) (f : ℕ → ℕ) (h : ℕ) (x : Bits) :=
  {t ∈ A | ∃ n, f (address x n) ≤ t ∧ t ≤ f (address x n) + address x n + h}

theorem scatter (p : Frequent A h) :
    ∃ F : Bits → Dates, (∀ x, F x ⊆ A ∧ Frequent (F x) h) ∧
      ∀ x y, x ≠ y → Thin (F x ∩ F y) := by
  obtain ⟨f,v,e⟩ := allocate p
  have g : StrictMono f := strictMono_nat_of_lt_succ (fun i => by have := e i; omega)
  have l {j k : ℕ} (b : j < k) : f j+j+h < f k := (e j).trans_le (g.monotone b)
  refine ⟨sliver A f h,fun x => ⟨fun _ z => z.1,?_⟩,?_⟩
  · intro m L
    let k := address x (m+L)
    have a : m+L ≤ k := level _ _
    have u := g.id_le k
    refine ⟨f k,by omega,fun j r s => ?_⟩
    obtain ⟨t,q,w,b⟩ := v k j r (by omega)
    refine ⟨t,⟨q,m+L,?_,?_⟩,w,b⟩
    · exact r.trans w
    · change t ≤ f k + k + h
      omega
  · intro x y d
    obtain ⟨i,z⟩ := Function.ne_iff.mp d
    let B := (Finset.range (i+1)).sup fun j => address x j
    refine ⟨f (B+1),?_⟩
    rintro t ⟨⟨_,m,a,b⟩,⟨_,n,c',e'⟩⟩
    have q : address x m = address y n := by
      rcases lt_trichotomy (address x m) (address y n) with u|u|u
      · have := l u
        omega
      · exact u
      · have := l u
        omega
    have u : address x m ≤ B := Finset.le_sup (f:=address x)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (distinct q z)))
    exact b.trans_lt (l (Nat.lt_succ_of_le u))

end
end Joint

#print axioms Joint.many_bits
#print axioms Joint.level
#print axioms Joint.distinct
#print axioms Joint.allocate
#print axioms Joint.scatter
