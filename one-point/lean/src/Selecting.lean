import ReadingHue
/-! Marked labels designate one question by their first selection. Their remaining selections have to give an infinite clique in the associated graph. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}

abbrev Tag := Bool × Bank × Word × Hue
def dark (A : Bank) : Tag := (false,A,fun _ => false,0)
def lit (A : Bank) (s : Word) (z : Hue) : Tag := (true,A,s,z)
def stock := lit (fun _ _ _ => false) (fun _ => false) 0

def pick (s : Word) (i : ℕ) := s i = true ∧ ∀ j < i, s j = false
def laterOn (s : Word) (i : ℕ) := {j | i < j ∧ s j = true}
def certified (A : Bank) (s : Word) (i : ℕ) := pick s i ∧ Clique (A i) (laterOn s i)

def enough (s : Word) (r k : ℕ) := ∃ j < k, r ≤ j ∧ s j = true
def consistent (A : Bank) (s : Word) (k : ℕ) :=
  ∀ i < k, pick s i → ∀ a < k, ∀ b < k, i < a → a < b → s a = true → s b = true → A i a b = true

theorem one_pick (p : pick s i) (q : pick s j) : i = j := by
  rcases lt_trichotomy i j with t|t|t
  · exact (Bool.noConfusion (p.1.symm.trans (q.2 _ t)))
  · exact t
  · exact (Bool.noConfusion (q.1.symm.trans (p.2 _ t)))

theorem code_exists (v : HasClique (A i)) : ∃ s, certified A s i := by
  obtain ⟨J,d,p⟩ := v
  let s : Word := fun j => decide (j = i ∨ i < j ∧ j ∈ J)
  refine ⟨s,⟨by simp [s],fun j h => by simp [s,h.ne,not_lt_of_ge h.le]⟩,?_,?_⟩
  · intro n
    obtain ⟨t,e,q⟩ := d (n+i+1)
    exact ⟨t,⟨by omega,decide_eq_true (Or.inr ⟨by omega,e⟩)⟩,by omega⟩
  · intro a e b f h
    exact p a ((of_decide_eq_true e.2).resolve_left (ne_of_gt e.1)).2 b
      ((of_decide_eq_true f.2).resolve_left (ne_of_gt f.1)).2 h

theorem true_check (v : certified A s i) (k : ℕ) : consistent A s k := by
  intro j _ h a _ b _ l p q w
  obtain rfl := one_pick v.1 h
  exact v.2.2 a ⟨l,q⟩ b ⟨l.trans p,w⟩ p

theorem passing (v : certified A s i) (r : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ t ≤ r, enough s t k := by
  obtain ⟨j,h,d⟩ := v.2.1 r
  exact ⟨j+1,fun _ e _ l => ⟨j,e,l.trans d,h.2⟩⟩

theorem read_back (v : ∀ m n : ℕ, ∃ k ≥ n, ∃ r ≥ m, enough s r k ∧ consistent A s k) :
    ∃ i, certified A s i := by
  have e (m : ℕ) : ∃ j ≥ m, s j = true := by
    obtain ⟨_,_,_,a,⟨j,_,b,p⟩,_⟩ := v m 0
    exact ⟨j,a.trans b,p⟩
  have f : ∃ i, s i = true := by obtain ⟨i,_,p⟩ := e 0;exact ⟨i,p⟩
  let i := Nat.find f
  have q : pick s i := ⟨Nat.find_spec f,fun j b => Bool.eq_false_iff.mpr (Nat.find_min f b)⟩
  refine ⟨i,q,?_,?_⟩
  · intro n
    obtain ⟨j,a,b⟩ := e (n+i+1)
    exact ⟨j,⟨by omega,b⟩,by omega⟩
  · intro a h b l t
    obtain ⟨k,w,_,_,_,p⟩ := v 0 (b+1)
    exact p i (h.1.trans (t.trans_le (Nat.le_of_lt w))) q a (by omega) b (by omega) h.1 t h.2 l.2

end
end Lens

#print axioms Lens.one_pick
#print axioms Lens.code_exists
#print axioms Lens.true_check
#print axioms Lens.passing
#print axioms Lens.read_back
