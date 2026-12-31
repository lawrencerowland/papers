import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Compactness.Compact

/-!
Consecutive finite blocks and hitting a family of tests.

All statements concern arbitrary families of subsets of the naturals.
One can use positive days by excluding 0 from every test. No assumption of
uniformity over all tests is hidden in the word "eventually".
-/

namespace Blue
open Set

abbrev Tests := Set (Set ℕ)

def Hits (A : Set ℕ) (F : Tests) : Prop :=
  ∀ S ∈ F, ∃ i ∈ A, i ∈ S

def Unbounded (S : Set ℕ) : Prop :=
  ∀ n : ℕ, ∃ i ∈ S, n ≤ i

def InBlock (b : ℕ → ℕ) (j i : ℕ) : Prop := b j ≤ i ∧ i < b (j+1)

def Works (A : Set ℕ) (F : Tests) (b : ℕ → ℕ) : Prop :=
  ∀ S ∈ F, ∃ k, ∀ j ≥ k, ∃ i ∈ A ∩ S, InBlock b j i

def Timetable (A : Set ℕ) (F : Tests) : Prop :=
  ∃ b, b 0 = 0 ∧ StrictMono b ∧ Works A F b

def Bound (A : Set ℕ) (F : Tests) : Prop :=
  ∃ d : ℕ → ℕ, ∀ S ∈ F, ∃ k, ∀ j ≥ k, ∃ i ∈ A ∩ S, j ≤ i ∧ i < d j

def Select (A : Set ℕ) (b : ℕ → ℕ) (J : Set ℕ) :=
  {i ∈ A | ∃ j ∈ J, InBlock b j i}

variable {b : ℕ → ℕ} {A : Set ℕ} {F : Tests}

theorem disjoint_blocks (h : StrictMono b) {i j k : ℕ} (p : InBlock b j i)
    (q : InBlock b k i) : j = k := by
  rcases lt_trichotomy j k with lt | eq | gt
  · exact (not_lt_of_ge ((h.monotone lt).trans q.1) p.2).elim
  · exact eq
  · exact (not_lt_of_ge ((h.monotone gt).trans p.1) q.2).elim

theorem some_block (o : b 0 = 0) (h : StrictMono b) (i : ℕ) :
    ∃ j, InBlock b j i := by
  have e : ∃ n, i < b n := ⟨i+1,h.id_le (i+1)⟩
  have p := Nat.find_spec e
  cases d : Nat.find e with
  | zero => rw [d,o] at p; omega
  | succ j =>
    rw [d] at p
    exact ⟨j, le_of_not_gt (Nat.find_min e (by omega : j < Nat.find e)), p⟩

theorem all_selections :
    Works A F b ↔ ∀ J, Unbounded J → Hits (Select A b J) F := by
  constructor
  · intro w J u S s
    obtain ⟨k,e⟩ := w S s
    obtain ⟨j,jj,l⟩ := u k
    obtain ⟨i,⟨a,t⟩,ib⟩ := e j l
    exact ⟨i,⟨a,j,jj,ib⟩,t⟩
  · intro h S s
    by_contra! n
    let J := {j | ∀ i ∈ A ∩ S, ¬ InBlock b j i}
    have u : Unbounded J := by
      intro k
      obtain ⟨j,l,d⟩ := n k
      exact ⟨j,d,l⟩
    obtain ⟨i,⟨a,j,jj,ib⟩,t⟩ := h J u S s
    exact jj i ⟨a,t⟩ ib

def Ends (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => max (Ends d j + 1) (d (Ends d j))

theorem ends_mono (d : ℕ → ℕ) : StrictMono (Ends d) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [Ends]
  exact (le_max_left (Ends d j + 1) (d (Ends d j)))

theorem iff_bound : Timetable A F ↔ Bound A F := by
  constructor
  · rintro ⟨b,_,h,w⟩
    refine ⟨fun j => b (j+1),fun S s => ?_⟩
    obtain ⟨k,e⟩ := w S s
    refine ⟨k,fun j l => ?_⟩
    obtain ⟨i,a,p⟩ := e j l
    exact ⟨i,a,(h.id_le j).trans p.1,p.2⟩
  · rintro ⟨d,w⟩
    refine ⟨Ends d,rfl,ends_mono d,fun S s => ?_⟩
    obtain ⟨k,e⟩ := w S s
    refine ⟨k,fun j l => ?_⟩
    obtain ⟨i,a,p,q⟩ := e _ (l.trans ((ends_mono d).id_le j))
    refine ⟨i,a,p,lt_of_lt_of_le q ?_⟩
    rw [Ends]
    exact le_max_right _ _

theorem partition (o : b 0 = 0) (h : StrictMono b) (w : Works A F b)
    {ι : Type*} (c : ℕ → ι) (co : ∀ r, Unbounded {j | c j = r}) :
    ∃ P : ι → Set ℕ, (⋃ r, P r) = A ∧
      (∀ r s, r ≠ s → Disjoint (P r) (P s)) ∧ ∀ r, Hits (P r) F := by
  refine ⟨fun r => Select A b {j | c j = r},?_,?_,fun r => all_selections.mp w _ (co r)⟩
  · ext i
    rw [mem_iUnion]
    constructor
    · rintro ⟨_,a,_⟩
      exact a
    · intro a
      obtain ⟨j,p⟩ := some_block o h i
      exact ⟨c j,a,j,rfl,p⟩
  · intro r s ne
    apply disjoint_left.mpr
    rintro i ⟨_,j,z,p⟩ ⟨_,k,y,q⟩
    change c j = r at z
    change c k = s at y
    exact ne (z.symm.trans ((congrArg c (disjoint_blocks h p q)).trans y))

theorem countable (t : Timetable A F) :
    ∃ P : ℕ → Set ℕ, (⋃ r, P r) = A ∧
      (∀ r s, r ≠ s → Disjoint (P r) (P s)) ∧ ∀ r, Hits (P r) F := by
  obtain ⟨b,o,h,w⟩ := t
  apply partition o h w (fun j => (Nat.unpair j).1)
  intro r n
  exact ⟨Nat.pair r n,by simp, Nat.right_le_pair _ _⟩

theorem two (t : Timetable A F) :
    ∃ B C : Set ℕ, B ∪ C = A ∧ Disjoint B C ∧ Hits B F ∧ Hits C F := by
  obtain ⟨b,o,h,w⟩ := t
  let J : Set ℕ := {j | j % 2 = 0}
  have u : Unbounded J := fun n => ⟨2*n,by simp [J],by omega⟩
  have v : Unbounded Jᶜ := fun n => ⟨2*n+1,by change ¬(2*n+1) % 2 = 0; omega,by omega⟩
  refine ⟨Select A b J, Select A b Jᶜ, ?_, ?_, all_selections.mp w _ u,
    all_selections.mp w _ v⟩
  · ext i
    constructor
    · rintro (p|p) <;> exact p.1
    · intro a
      obtain ⟨j,p⟩ := some_block o h i
      by_cases d : j ∈ J
      · exact Or.inl ⟨a,j,d,p⟩
      · exact Or.inr ⟨a,j,d,p⟩
  · apply disjoint_left.mpr
    rintro i ⟨_,j,z,p⟩ ⟨_,k,y,q⟩
    exact y ((disjoint_blocks h p q) ▸ z : k ∈ J)

end Blue

#print axioms Blue.disjoint_blocks
#print axioms Blue.some_block
#print axioms Blue.all_selections
#print axioms Blue.ends_mono
#print axioms Blue.iff_bound
#print axioms Blue.partition
#print axioms Blue.countable
#print axioms Blue.two
