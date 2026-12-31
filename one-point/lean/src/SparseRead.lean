import AddressTest
/-! Any prescribed succession of addresses can be read from raw symbols alone, with arbitrarily large requested gaps. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {A B : Bank} {i j n k m a b : ℕ} {q : Address}
variable {Y : Type} {R : Bank → ℕ → Y} {y x u : ℕ → Y}
variable {f s : ℕ → ℕ} {D : ℕ → Address}


def gapsAbove (f s : ℕ → ℕ) :=
  f 0 < s 0 ∧ ∀ n, s n + max (f n) (f (n+1)) < s (n+1)

theorem gaps_increasing (h : gapsAbove f s) : StrictMono s :=
  strictMono_nat_of_lt_succ fun n => lt_of_le_of_lt (Nat.le_add_right _ _) (h.2 n)

theorem gaps_above (h : gapsAbove f s) (n : ℕ) : f n < s n := by
  cases n with
  | zero => exact h.1
  | succ n => have := h.2 n;omega

theorem recode (f : ℕ → ℕ) (D : ℕ → Address) :
    ∃ s, gapsAbove f s ∧ ∀ n, s n ∈ reads rawAt (D n) := by
  choose l r h using read_again
  let s := Nat.rec (motive:=fun _ => ℕ) (l (D 0) (f 0+1))
    (fun n u => l (D (n+1)) (u+max (f n) (f (n+1))+1))
  refine ⟨s,⟨h _ _,fun n => h (D (n+1)) (s n+max (f n) (f (n+1))+1)⟩,?_⟩
  rintro (_|n)
  · exact r (D 0) _
  · exact r (D (n+1)) _

def blockEnd : ℕ → ℕ
  | 0 => 0
  | n+1 => (n+1)*(blockEnd n+1)

theorem block_big (n : ℕ) : n * (blockEnd n+1) + blockEnd n < blockEnd (n+1) := by
  rw [blockEnd,Nat.succ_mul]
  omega

theorem block_grows : StrictMono blockEnd :=
  strictMono_nat_of_lt_succ fun n => lt_of_le_of_lt (Nat.le_add_left _ _) (block_big n)

def job (n : ℕ) : Address := (n.unpair.1,n.unpair.2.unpair.1,n.unpair.2.unpair.2.unpair.1)

theorem job_late (q : Address) (m : ℕ) : ∃ j ≥ m, job j = q := by
  obtain ⟨a,b,c⟩ := q
  refine ⟨Nat.pair a (Nat.pair b (Nat.pair c m)),?_,by simp [job]⟩
  exact (Nat.right_le_pair _ _).trans ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _))

def assigned (n : ℕ) := ∃ j, blockEnd j ≤ n ∧ n < blockEnd (j+1)
def workload (n : ℕ) : Address :=
  if h : assigned n then job (choose h) else (0,0,0)

theorem work_here (a : blockEnd j ≤ n) (b : n < blockEnd (j+1)) : workload n = job j := by
  have p : assigned n := ⟨j,a,b⟩
  rw [workload,dif_pos p]
  congr 1
  obtain ⟨l,d⟩ := choose_spec p
  have e := block_grows.lt_iff_lt.mp (l.trans_lt b)
  have g := block_grows.lt_iff_lt.mp (a.trans_lt d)
  omega

def repeatedRead (R : Bank → ℕ → Y) :=
  ∀ q : Address, ∀ m : ℕ, ∃ a b : ℕ, m ≤ a ∧ m * (a+1) + a < b ∧
    ∀ i, a ≤ i → i < b → i ∈ reads R q

theorem sparse_schedule (f : ℕ → ℕ) : ∃ s, gapsAbove f s ∧
    repeatedRead (fun A n => rawAt A (s n)) := by
  obtain ⟨s,w,r⟩ := recode f workload
  refine ⟨s,w,fun q m => ?_⟩
  obtain ⟨j,e,u⟩ := job_late q m
  refine ⟨blockEnd j,blockEnd (j+1),e.trans (block_grows.id_le j),?_,fun i a b => ?_⟩
  · exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right _ e) _) (block_big j)
  · have h := r i
    rw [work_here a b,u] at h
    exact h
end
end Lens

#print axioms Lens.gaps_increasing
#print axioms Lens.gaps_above
#print axioms Lens.recode
#print axioms Lens.block_big
#print axioms Lens.block_grows
#print axioms Lens.job_late
#print axioms Lens.work_here
#print axioms Lens.sparse_schedule
