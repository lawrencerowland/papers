import Scattered

/-! The assignment to finite bundles of times is allowed to be arbitrary. -/
namespace Joint
open Set Classical
noncomputable section

def Escapes (u : ℕ → ℕ) := ∀ m, ∃ N, ∀ t ≥ N, m ≤ u t

variable {A : Dates} {h : ℕ} {u : ℕ → ℕ}

theorem Escapes.only_finite (e : Escapes u) (B : Dates) (q : Thin B) :
    Thin (u ⁻¹' B) := by
  obtain ⟨m,h⟩ := q
  obtain ⟨N,v⟩ := e m
  exact ⟨N,fun t b => not_le.mp (fun l => (h (u t) b).not_le (v t l))⟩

theorem Escapes.id : Escapes (fun n => n) := fun m => ⟨m,fun _ p => p⟩

theorem ranges (p : Frequent A h) (e : Escapes u) :
    ∃ f g : ℕ → ℕ, StrictMono g ∧ (∀ n, n ≤ f n ∧ Run A h (f n) n) ∧
      ∀ n t, f n ≤ t → t ≤ f n+n+h → g n ≤ u t ∧ u t < g (n+1) := by
  have w (i m : ℕ) : ∃ a ≥ i, Run A h a i ∧ ∀ t ≥ a, m ≤ u t := by
    obtain ⟨N,v⟩ := e m
    obtain ⟨a,l,r⟩ := p (i+N) i
    exact ⟨a,by omega,r,fun t j => v t (by omega)⟩
  choose z l v q using w
  let s := fun i m => (Finset.range (z i m+i+h+1)).sup u
  let g := Nat.rec (motive:=fun _ => ℕ) 0 (fun i m => m + s i m + 1)
  let f := fun i => z i (g i)
  refine ⟨f,g,strictMono_nat_of_lt_succ ?_,fun i => ⟨l i _,v i _⟩,?_⟩
  · intro i
    exact Nat.lt_succ_of_le (Nat.le_add_right (g i) (s i (g i)))
  · intro n t a b
    refine ⟨q _ _ _ a,?_⟩
    have r : u t ≤ s n (g n) := Finset.le_sup (f:=u)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le b))
    change u t < g n+s n (g n)+1
    omega

def bundles (g : ℕ → ℕ) (x : Bits) :=
  {t | ∃ i, g (address x i) ≤ t ∧ t < g (address x i+1)}

theorem divide (p : Frequent A h) (e : Escapes u) :
    ∃ F : Bits → Dates, (∀ x, Frequent (A ∩ (u ⁻¹' F x)) h) ∧
      ∀ x y, x ≠ y → Thin (F x ∩ F y) := by
  obtain ⟨f,g,w,x',v⟩ := ranges p e
  refine ⟨bundles g,fun x m L => ?_,?_⟩
  · let n := address x (m+L)
    have a : m+L ≤ n := level _ _
    have l := (x' n).1
    refine ⟨f n,by omega,fun j r s => ?_⟩
    obtain ⟨t,q,z,b⟩ := (x' n).2 j r (by omega)
    exact ⟨t,⟨q,m+L,v n t (by omega) (by omega)⟩,z,b⟩
  · intro x y d
    obtain ⟨i,z⟩ := Function.ne_iff.mp d
    let B := (Finset.range (i+1)).sup fun j => address x j
    refine ⟨g (B+1),?_⟩
    rintro t ⟨⟨m,a,b⟩,⟨n,c',e'⟩⟩
    have q : address x m = address y n := by
      rcases lt_trichotomy (address x m) (address y n) with z|z|z
      · exact (b.not_le ((w.monotone z).trans c')).elim
      · exact z
      · exact (e'.not_le ((w.monotone z).trans a)).elim
    have r : address x m ≤ B := Finset.le_sup (f:=address x)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (distinct q z)))
    exact b.trans_le (w.monotone (Nat.succ_le_succ r))

end
end Joint

#print axioms Joint.Escapes.only_finite
#print axioms Joint.Escapes.id
#print axioms Joint.ranges
#print axioms Joint.divide
