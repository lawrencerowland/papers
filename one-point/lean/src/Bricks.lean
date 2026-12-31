import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Finset.Lattice
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.PushNeg

/-!
Binary words cut to finite length. The relation 'Built' allows a single
optional spacer between adjacent blocks. Iterating this rule adds no new
spacers at the ends of a block.
-/
namespace Blue
abbrev Word := ℕ → Bool

def Often (P : ℕ → Prop) := ∃ h, ∀ a : ℕ, ∃ t, a ≤ t ∧ t ≤ a + h ∧ P t
def Uniform (x : Word) := ∀ k, Often (fun t => ∀ i < k, x (t+i) = x i)

theorem Often.weaken {P Q : ℕ → Prop} (h : Often P) (e : ∀ t, P t → Q t) : Often Q := by
  obtain ⟨d,w⟩ := h
  refine ⟨d,fun a => ?_⟩
  obtain ⟨t,l,u,p⟩ := w a
  exact ⟨t,l,u,e t p⟩

theorem Often.late {P : ℕ → Prop} (h : Often P) (n : ℕ) : ∃ i, n ≤ i ∧ P i := by
  obtain ⟨d,w⟩ := h
  obtain ⟨i,l,_,v⟩ := w n
  exact ⟨i,l,v⟩

namespace Signal
structure Block where
  n : ℕ
  val : Word
  pos : 0 < n

def neg (x : Block) : Block := ⟨x.n,fun i => !(x.val i),x.pos⟩

def join (x : Block) (g : ℕ) (y : Block) : Block where
  n := x.n + g + y.n
  val := fun i => if i < x.n then x.val i else y.val (i-(x.n+g))
  pos := by have := x.pos; omega

/-- Place x in y starting at a. -/
structure At (x y : Block) (a : ℕ) : Prop where
  fits : a+x.n ≤ y.n
  read : ∀ i < x.n, y.val (a+i) = x.val i

variable {x y z : Block} {a b g i j k l r u m n : ℕ}
theorem At.self (x : Block) : At x x 0 := ⟨by simp,by simp⟩

theorem At.thenAt (h : At x y a) (w : At y z b) : At x z (b+a) := by
  have p := h.fits
  have q := w.fits
  refine ⟨by omega,fun i e => ?_⟩
  rw [Nat.add_assoc,w.read _ (by omega),h.read _ e]

theorem At.negAt (h : At x y a) : At (neg x) (neg y) a := by
  refine ⟨h.fits,fun i e => ?_⟩
  exact congrArg Bool.not (h.read i e)

theorem front (x : Block) (g : ℕ) (y : Block) : At x (join x g y) 0 := by
  refine ⟨by simp [join]; omega,fun i e => by simp [join,e]⟩

theorem back (x : Block) (g : ℕ) (y : Block) : At y (join x g y) (x.n+g) := by
  refine ⟨le_rfl,fun i _ => ?_⟩
  simp [join,show ¬x.n+g+i < x.n by omega]

theorem inv (x : Block) : neg (neg x) = x := by
  cases x
  simp [neg]

inductive Built (F : Bool → Block) : Block → Prop
| root (b : Bool) : Built F (F b)
| turn {x : Block} : Built F x → Built F (neg x)
| add {x y : Block} (g : ℕ) : g ≤ 1 → Built F x → Built F y → Built F (join x g y)

variable {F G : Bool → Block}

theorem Built.down (h : Built G x) (w : ∀ b, Built F (G b)) : Built F x := by
  induction h with
  | root b => exact w b
  | turn _ ih => exact .turn ih
  | add g p _ _ hx hy => exact .add g p hx hy

/-- Some signed constituent begins within one block length (plus one)
of a cut. Near the right endpoint it can lie on the left. -/
theorem Built.near (h : Built F x) (L : ℕ) (same : ∀ b, (F b).n = L) {a : ℕ}
    (p : a ≤ x.n) :
    ∃ b t, (At (F b) x t ∨ At (neg (F b)) x t) ∧ t ≤ a+1 ∧ a ≤ t+L := by
  induction h generalizing a with
  | root b =>
    rw [same] at p
    exact ⟨b,0,Or.inl (At.self _),by omega,by omega⟩
  | turn _ ih =>
    obtain ⟨b,t,l,o,u⟩ := ih p
    refine ⟨b,t,?_,o,u⟩
    rcases l with z|z
    · exact Or.inr z.negAt
    · have := z.negAt
      rw [inv] at this
      exact Or.inl this
  | @add x y g small _ _ hx hy =>
    change a ≤ x.n + g + y.n at p
    by_cases q : a ≤ x.n
    · obtain ⟨b,t,l,o,u⟩ := hx q
      refine ⟨b,t,?_,o,u⟩
      simpa only [Nat.zero_add] using
        l.imp (fun z => z.thenAt (front x g y)) (fun z => z.thenAt (front x g y))
    · obtain ⟨b,t,l,o,u⟩ := hy (show a-(x.n+g) ≤ y.n by omega)
      exact ⟨b,x.n+g+t,l.imp (fun z => z.thenAt (back x g y))
        (fun z => z.thenAt (back x g y)),by omega,by omega⟩

/-- c+1 copies, with gap g. -/
def stack (x : Block) (g : ℕ) : ℕ → Block
  | 0 => x
  | c+1 => join (stack x g c) g x

theorem stack_n (x : Block) (g c : ℕ) :
    (stack x g c).n = c * (x.n+g) + x.n := by
  induction c with
  | zero => simp [stack]
  | succ c ih =>
    simp only [stack,join,ih,Nat.succ_mul]
    omega

theorem Built.stack_built (h : Built F x) {g : ℕ} (d : g ≤ 1) (c : ℕ) :
    Built F (stack x g c) := by
  induction c with
  | zero => exact h
  | succ c ih => exact .add _ d ih h

theorem stacked (x : Block) (g : ℕ) (p : j ≤ k) :
    At x (stack x g k) (j * (x.n+g)) := by
  induction k with
  | zero =>
    have : j = 0 := by omega
    subst j
    simpa [stack] using At.self x
  | succ k ih =>
    rw [stack]
    by_cases q : j ≤ k
    · simpa only [Nat.zero_add] using (ih q).thenAt (front (stack x g k) g x)
    · have r : j = k+1 := by omega
      rw [r,Nat.succ_mul,←Nat.add_assoc,←stack_n]
      exact back _ _ _

theorem stack_read (x : Block) {c i : ℕ} (h : i < c+1) :
    At x (stack x 0 c) (i * x.n) := by
  simpa only [Nat.add_zero] using stacked x 0 (Nat.le_of_lt_succ h)

theorem repeated {c i : ℕ} (p : i < (stack x 0 c).n) :
    (stack x 0 c).val i = x.val (i % x.n) := by
  have l : i/x.n < c+1 := by
    rw [Nat.div_lt_iff_lt_mul x.pos,Nat.succ_mul]
    simpa only [stack_n,Nat.add_zero] using p
  have z := (stack_read x l).read _ (Nat.mod_lt i x.pos)
  rw [Nat.mul_comm,Nat.div_add_mod] at z
  exact z

end Signal
end Blue

#print axioms Blue.Often.weaken
#print axioms Blue.Often.late
#print axioms Blue.Signal.At.self
#print axioms Blue.Signal.At.thenAt
#print axioms Blue.Signal.At.negAt
#print axioms Blue.Signal.front
#print axioms Blue.Signal.back
#print axioms Blue.Signal.inv
#print axioms Blue.Signal.Built.down
#print axioms Blue.Signal.Built.near
#print axioms Blue.Signal.stack_n
#print axioms Blue.Signal.Built.stack_built
#print axioms Blue.Signal.stacked
#print axioms Blue.Signal.stack_read
#print axioms Blue.Signal.repeated
