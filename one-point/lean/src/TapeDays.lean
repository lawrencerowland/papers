import ActivePositions
import InputDays
/-! Even complete raw tape bits and the entire display together consult at most one input edge on each day. Choose admissible days separately for each question. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}

variable {H : Shade → Dates}

theorem put_two {U : Dates} (d : longRuns U) (k m : ℕ) (w : 0 < m) :
    ∃ a, ∀ t, 5*(m*(4+size k*(a+1))-m) ≤ t → t < 5*(m*((4+size k*(a+1))+1)) → t ∈ U := by
  let b := 5*(m*size k)
  have v : 0 < b := Nat.mul_pos (by decide) (Nat.mul_pos w (size_pos k))
  obtain ⟨n,g⟩ := d (25*m+b)
  refine ⟨n/b,fun t h e => ?_⟩
  have u := Nat.mod_lt n v
  have j := Nat.div_add_mod n b
  have q : 5*(m*(4+size k*(n/b+1))) = 20*m+b*(n/b)+b := by
    rw [Nat.mul_add m,Nat.mul_succ (size k),Nat.mul_add m (size k*(n/b)),←Nat.mul_assoc]
    dsimp only [b]
    rw [Nat.mul_assoc 5 (m*size k)]
    omega
  rw [Nat.mul_succ m (4+size k*(n/b+1))] at e
  have r := g (t-n) (by omega)
  rwa [Nat.add_sub_of_le (by omega : n ≤ t)] at r

variable [Layout]

def planned (H : Shade → Dates) := ∀ k t, window k t → t ∈ H (ask (issue k))

theorem arrange (d : roomFor H) : ∃ τ : Layout, @planned τ H := by
  have w (k m : ℕ) :
      ∃ a, ∀ t, 5*(m*(4+size k*(a+1))-m) ≤ t → t < 5*(m*((4+size k*(a+1))+1)) → t ∈ H (ask (issue k)) := by
    by_cases q : 0 < m
    · exact put_two (d _ (clopen _)) k m q
    · exact ⟨0,fun t _ e => by rw [show m=0 by omega] at e;omega⟩
  choose f e using w
  refine ⟨⟨f⟩,fun k t u => ?_⟩
  exact e k _ t u.1 u.2

def observed (t : ℕ) (A : Bank) :=
  ((beginTape A).val t,screen (nextBit^[t] (beginTape A)))

theorem depends (h : observed t A ≠ observed t B) :
    ∃ k, window k t ∧ address A k ≠ address B k := by
  by_cases a : (beginTape A).val t = (beginTape B).val t
  · exact active_screen (A:=A) (B:=B) (t:=t) fun b => h (Prod.ext a b)
  · exact active_tape a

theorem one_edge (v : planned H) (t : ℕ) : ∃ i a b, ∀ A B : Bank,
    (t ∈ H (ask i) → A i a b = B i a b) → observed t A = observed t B := by
  by_cases u : ∃ k, window k t
  · obtain ⟨k,q⟩ := u
    refine ⟨issue k,row k,column k,fun A B h => ?_⟩
    by_contra d
    obtain ⟨l,a,b⟩ := depends d
    obtain rfl := one_window q a
    exact b (h (v _ _ a))
  · refine ⟨0,0,0,fun _ _ _ => ?_⟩
    by_contra e
    obtain ⟨k,r,_⟩ := depends e
    exact u ⟨k,r⟩
end
end Lens

#print axioms Lens.put_two
#print axioms Lens.arrange
#print axioms Lens.depends
#print axioms Lens.one_edge
