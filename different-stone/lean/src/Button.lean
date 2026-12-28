import FiniteReaders
import Mathlib.Data.Set.Countable

/- With only one possible instruction, exact agreement between the
   installed personal possibilities and bench reachability forces a
   return after a positive number of presses. Hence every individual
   response has finite range, even with infinitely many settings. -/
open TheoremIV Bearer Finset
open scoped Classical
namespace Trays
namespace FiniteReaders
open Instruments
variable {V W D : Type} {f : D → W → List Unit → V}

theorem period (menu : ExactMenu f Replies) (i : D) (w : W) :
    ∃ p : ℕ, 0 < p ∧ ∀ n : ℕ,
      f i w (List.replicate (p+n) ()) = f i w (List.replicate n ()) := by
  have next : Replies (f i w) (After (f i w) [()]) := ⟨[()],rfl⟩
  obtain ⟨v,h⟩ := (menu i w _).mpr next
  obtain ⟨u,e⟩ := (menu i v _).mp (show Menu f i (f i w) from ⟨w,rfl⟩)
  rw [h] at e
  refine ⟨u.length+1,Nat.succ_pos _,?_⟩
  intro n
  have unary : u = List.replicate u.length () :=
    List.eq_replicate_of_mem (fun b _ => Subsingleton.elim _ _)
  rw [List.replicate_add,List.replicate_succ,←unary]
  exact congrFun e (List.replicate n ())

theorem unary_isolated (menu : ExactMenu f Replies) (i : D) (w : W) :
    Isolates f i w := by
  obtain ⟨p,pos,e⟩ := period menu i w
  let a := fun n : ℕ => f i w (List.replicate n ())
  let S := (Finset.range p).image a
  have inside (n : ℕ) : a n ∈ S := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h : n < p
      · exact mem_image_of_mem _ (mem_range.mpr h)
      have m := ih (n-p) (by omega)
      have k : a (p+(n-p)) = a (n-p) := e _
      rw [show p+(n-p)=n by omega] at k
      exact k.symm ▸ m
  apply finite_range S
  intro x
  have unary : x = List.replicate x.length () :=
    List.eq_replicate_of_mem (fun b _ => Subsingleton.elim _ _)
  rw [unary]
  exact inside _

theorem one_button (menu : ExactMenu f Replies) (here : W) (i : D) (w : W) :
    Scott (installation D here) (Allowed f) (some i) w ↔
    Flag (installation D here) (plus f) (some i) w := by
  rw [criterion]
  exact ⟨fun h => h (unary_isolated menu i w),fun h _ => h⟩

theorem one_button_recovery (menu : ExactMenu f Replies) {here : W} (p : Passes f here)
    (i : D) (w : W) : Flag (installation D here) (plus f) (some i) w :=
  (one_button menu here i w).mp (all_pass p _ _)

/-- Countably many conjunctions recover the full verdict on a countable
    alphabet. Other new properties must still respect raw equality. -/
theorem countable {X : Type} [Countable V] (g : D → W → X → V) (here : W)
    (A : Property (Option D) W → Prop)
    (inc : ∀ P, Allowed g P → A P) (ref : ∀ P, A P → Admit (plus g) P)
    (count : ∀ P : ℕ → Property (Option D) W, (∀ n, A (P n)) → A (fun j v => ∀ n, P n j v))
    (i : D) (w : W) :
    Scott (installation D here) A (some i) w ↔
    Flag (installation D here) (plus g) (some i) w := by
  obtain ⟨code,inj⟩ := Countable.exists_injective_nat V
  let R := fun n : ℕ => plus (glass g (fun a => decide (code a = n)))
  let T := fun n => Point (R n) (R n (some i) w)
  let Q := fun j v => ∀ n, T n j v
  have ad : A Q := count T (fun n => inc _ ⟨Bool,inferInstance,fun a => decide (code a = n),tests _ _⟩)
  have exactQ (j v) (p : Q j v) : plus g j v = plus g (some i) w := by
    cases j with
    | none => exact Option.noConfusion (show R 0 none v = R 0 (some i) w from p 0)
    | some j =>
      apply congrArg some
      funext x
      let n := code (g i w x)
      have e : R n (some j) v = R n (some i) w := p n
      exact inj (of_decide_eq_true (show decide (code (g j v x) = n) = true from
        (congrFun (Option.some.inj e) x).trans (decide_eq_true rfl)))
  rw [direct]
  constructor
  · intro h v r
    have ess : Essence (installation D here) A Q (some i) w :=
      ⟨fun _ => rfl,fun Y y u l _ j _ p => (ref _ y _ _ _ _ (exactQ j l p)).mpr u⟩
    obtain ⟨j,b,p⟩ := h Q ad ess v r
    exact ⟨j,b,exactQ _ _ p⟩
  · intro h P b e v r
    obtain ⟨j,m,k⟩ := h v r
    exact ⟨j,m,(ref P b _ _ _ _ k).mpr e.1⟩

end FiniteReaders
end Trays

#print axioms Trays.FiniteReaders.period
#print axioms Trays.FiniteReaders.unary_isolated
#print axioms Trays.FiniteReaders.one_button
#print axioms Trays.FiniteReaders.one_button_recovery
#print axioms Trays.FiniteReaders.countable
