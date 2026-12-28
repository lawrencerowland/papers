import NaturalTime
open Set Function
namespace Feedback
variable {n m k l b t i j r s u v p q a d h z : ℕ}
variable {A B R E D U V : Set ℕ+}
variable {P Q Y : Block} {Dly : Block → ℕ} {x y zed : Tape} {F : Finset Block}

/- A shorter block must occur at both ends of a longer one,
   and inside every sufficiently long interval of it. -/

def span (Dly : Block → ℕ) (P : Block) := Dly P + 3*P.size

structure carries (Dly : Block → ℕ) (P Q : Block) : Prop where
  small : P.size ≤ Q.size
  head : matchAt Q.word P 0
  tail : matchAt Q.word P (Q.size-P.size)
  inside : ∀ a b, b ≤ Q.size → a+span Dly P ≤ b →
    ∃ t, a ≤ t ∧ t+P.size ≤ b ∧ matchAt Q.word P t

theorem itself (Dly : Block → ℕ) (P : Block) : carries Dly P P := by
  have g : matchAt P.word P 0 := fun i _ => by rw [Nat.zero_add]
  refine ⟨le_rfl,g,by rw [Nat.sub_self];exact g,fun a b l d => ?_⟩
  have := P.big
  unfold span at d
  omega

theorem nest (h : matchAt y Q s) (u : matchAt Q.word P t) (l : t+P.size ≤ Q.size) :
    matchAt y P (s+t) := by
  intro i p
  rw [Nat.add_assoc,h _ (by omega),u _ p]

theorem transport (p : matchAt x P t) (l : a ≤ t) (r : t+P.size ≤ b)
    (h : ∀ i, a ≤ i → i < b → y i = x i) : matchAt y P t := by
  intro i u
  rw [h _ (by omega) (by omega),p _ u]

/- Suppose a supported placement of P lies at least its own
   length inside a test window, and overlaps a stored copy of Q.
   The window either contains an end copy or lies inside Q. -/
theorem overlap (d : carries Dly P Q) (v : matchAt x Q s) (w : a+span Dly P ≤ b)
    (l : a+P.size ≤ u) (r : u+2*P.size ≤ b)
    (h : s < u+P.size) (k : u < s+Q.size) :
    ∃ t, s ≤ t ∧ t+P.size ≤ s+Q.size ∧ a ≤ t ∧ t+P.size ≤ b ∧ matchAt x P t := by
  have := d.small
  by_cases e : a ≤ s
  · refine ⟨s+0,by omega,by omega,by omega,by omega,nest v d.head (by omega)⟩
  by_cases g : s+Q.size ≤ b
  · refine ⟨s+(Q.size-P.size),by omega,by omega,by omega,by omega,nest v d.tail (by omega)⟩
  obtain ⟨t,f,q,m⟩ := d.inside (a-s) (b-s) (by omega) (by omega)
  exact ⟨s+t,by omega,by omega,by omega,by omega,nest v m (by omega)⟩

/- The test window [a,b) may extend beyond the gap [l,r).
   The proposed placement, and the actual copy we find,
   must both be wholly inside the gap. -/
def covers (Dly : Block → ℕ) (R : Set ℕ+) (F : Finset Block) (x : Tape) (l r : ℕ) :=
  ∀ P ∈ F, ∀ u, l ≤ u → u+P.size ≤ r → fits R P u →
    ∀ a b, a+span Dly P ≤ b → a+P.size ≤ u → u+2*P.size ≤ b →
      ∃ t, l ≤ t ∧ t+P.size ≤ r ∧ a ≤ t ∧ t+P.size ≤ b ∧ matchAt x P t

theorem copy_covers (p : covers Dly R F x l r)
    (h : ∀ i, l ≤ i → i < r → y i = x i) : covers Dly R F y l r := by
  intro P e u d f g a b v w z
  obtain ⟨t,i,j,k,o,m⟩ := p P e u d f g a b v w z
  exact ⟨_,i,j,k,o,transport m i j h⟩

theorem merge (g : l ≤ s) (h : s+Q.size ≤ r) (v : matchAt x Q s)
    (large : ∀ P ∈ F, ∀ u, l ≤ u → u+P.size ≤ r → fits R P u → carries Dly P Q)
    (left : covers Dly R F x l s) (right : covers Dly R F x (s+Q.size) r) :
    covers Dly R F x l r := by
  intro P e u d f m a b p q y
  by_cases c : u+P.size ≤ s
  · obtain ⟨t,i,j,k,o,z⟩ := left P e u d c m a b p q y
    exact ⟨t,i,by omega,k,o,z⟩
  by_cases c' : s+Q.size ≤ u
  · obtain ⟨t,i,j,k,o,z⟩ := right P e u c' f m a b p q y
    exact ⟨t,by omega,j,k,o,z⟩
  obtain ⟨t,i,j,k,o,z⟩ := overlap (large P e u d f m) v p q y (by omega) (by omega)
  exact ⟨t,by omega,by omega,k,o,z⟩

theorem skip (Dly : Block → ℕ) (R : Set ℕ+) (F : Finset Block) (x : Tape) (l : ℕ) :
    covers Dly R F x l l := by
  intro P _ _ d e
  have := P.big
  omega

end Feedback

#print axioms Feedback.itself
#print axioms Feedback.nest
#print axioms Feedback.transport
#print axioms Feedback.overlap
#print axioms Feedback.copy_covers
#print axioms Feedback.merge
#print axioms Feedback.skip
