import Mathlib.Algebra.Periodic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Lattice
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Countable
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Equiv.List
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Tactic.PushNeg
import Mathlib.Tactic.Positivity
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Order.Interval.Finset.Nat

/- Finite Boolean combinations and the two schedules used by
   the construction. The integer clock is the dyadic valuation
   away from zero. The slower schedule names a finite set. -/

open Set Function
namespace Return

abbrev Stock (W : Type) := (W → Prop) → Prop

structure Closed (A : Stock W) : Prop where
  const : ∀ a : Prop, A (fun _ => a)
  neg : ∀ P, A P → A (fun w => ¬P w)
  meet : ∀ P Q, A P → A Q → A (fun w => P w ∧ Q w)

def Incl (A B : Stock W) := ∀ P, A P → B P

namespace Shared
variable {I J : Type} {A : Stock I}
theorem sum_stock (a : Closed A) (S : Set J) (e : S.Finite) (f : J → I → Prop)
    (h : ∀ i ∈ S, A (f i)) : A (fun x => ∃ i ∈ S, f i x) := by
  revert h
  refine e.induction_on (C:=fun S => (∀ i ∈ S, A (f i)) →
    A (fun x => ∃ i ∈ S, f i x)) ?_ ?_
  · intro _
    simpa using a.const False
  intro i B _ _ ih g
  have t := a.neg _ (a.meet _ _ (a.neg _ (g i (Or.inl rfl)))
    (a.neg _ (ih (fun _ j => g _ (Or.inr j)))))
  simpa only [not_and_or,not_not,Set.exists_mem_insert] using t
end Shared

namespace Modal
variable {X J : Type} {T : Stock X} [Finite J]
theorem gathers (a : Closed T) (f : J → X → Prop) (l : ∀ j, T (f j)) :
    T (fun x => ∃ j, f j x) := by
  simpa using Shared.sum_stock a univ (finite_univ : (univ : Set J).Finite) f (fun j _ => l j)
end Modal

namespace Controls
abbrev Tag := Finset ℕ
abbrev Label := {f : Finset ℕ // f.Nonempty}

def chooseLamp (f : Label) (s : Tag) : ℕ :=
  if t : (f.val \ s).Nonempty then (f.val \ s).min' t else f.val.min' f.property

theorem on_label (f : Label) (s : Tag) : chooseLamp f s ∈ f.val := by
  unfold chooseLamp
  split
  next r => exact (Finset.mem_sdiff.mp (Finset.min'_mem _ r)).1
  exact Finset.min'_mem _ _

theorem picks_outside (f : Label) (s : Tag) (j : ℕ) (r : j ∈ f.val) (l : j ∉ s) :
    chooseLamp f s ∉ s := by
  have t : (f.val \ s).Nonempty := ⟨j,Finset.mem_sdiff.mpr ⟨r,l⟩⟩
  rw [chooseLamp,dif_pos t]
  exact (Finset.mem_sdiff.mp (Finset.min'_mem _ t)).2
end Controls
end Return

/- Label a time by its dyadic valuation. Times of every one label
   occur with bounded gaps. Immediately after a pulse of high rank
   we have a long interval containing only low ranks. -/
open Set Function
open scoped Classical
namespace Return.Track
variable {i j k l m n r : ℕ} {t u v : ℤ} {F U : Set ℕ}

def pulse : ℕ → ℤ → Prop
  | 0,t => t%2=1
  | n+1,t => t%2=0 ∧ pulse n (t/2)

def delay : ℕ → ℕ
  | 0 => 1
  | n+1 => 2 * delay n + 1

theorem unique (a : pulse m t) (b : pulse n t) : m = n := by
  induction m generalizing n t with
  | zero =>
    cases n
    · rfl
    simp only [pulse] at a b
    omega
  | succ m ih =>
    rw [pulse] at a
    cases n
    · rw [pulse] at b;omega
    rw [pulse] at b
    exact congrArg Nat.succ (ih a.2 b.2)

theorem appears (m : ℕ) (t : ℤ) :
    ∃ u, t ≤ u ∧ u ≤ t + delay m ∧ pulse m u := by
  induction m generalizing t with
  | zero =>
    by_cases h : t%2=1
    · exact ⟨t,le_rfl,by rw [delay];omega,h⟩
    exact ⟨t+1,by omega,by rw [delay];omega,by rw [pulse];omega⟩
  | succ m ih =>
    obtain ⟨v,a,b,d⟩ := ih ((t+1)/2)
    refine ⟨2*v,by omega,by rw [delay];omega,?_⟩
    rw [pulse]
    exact ⟨by omega,by rw [show 2*v/2=v by omega];exact d⟩

theorem low_after (a : pulse m t) (b : t < u) (c : u ≤ t + m) :
    ∃ n < m, pulse n u := by
  induction m generalizing t u with
  | zero => omega
  | succ m ih =>
    rw [pulse] at a
    by_cases h : u%2=1
    · exact ⟨0,Nat.zero_lt_succ _,h⟩
    obtain ⟨n,r,j⟩ := ih a.2 (show t/2 < u/2 by omega) (by omega)
    exact ⟨n+1,by omega,by rw [pulse];exact ⟨by omega,j⟩⟩

theorem positive_rank (a : pulse n t) : t ≠ 0 := by
  induction n generalizing t with
  | zero => rw [pulse] at a;omega
  | succ n ih =>
    rw [pulse] at a
    have z := ih a.2
    omega

theorem bounded_rank (a : pulse n t) : n < t.natAbs := by
  induction n generalizing t with
  | zero => have h := positive_rank a;omega
  | succ n ih =>
    rw [pulse] at a
    have z := ih a.2
    omega

noncomputable def rank (t : ℤ) :=
  if h : ∃ n, n < t.natAbs ∧ pulse n t then Nat.find h else 0

theorem reads (p : pulse n t) : rank t = n := by
  have h : ∃ k, k < t.natAbs ∧ pulse k t := ⟨n,bounded_rank p,p⟩
  rw [rank,dif_pos h]
  exact unique (Nat.find_spec h).2 p

theorem bounded_gaps (m : ℕ) (t : ℤ) :
    ∃ u, t ≤ u ∧ u ≤ t + delay m ∧ rank u = m := by
  obtain ⟨u,a,b,p⟩ := appears m t
  exact ⟨u,a,b,reads p⟩

theorem low_block (p : pulse m t) (b : t < u) (c : u ≤ t+m) : rank u < m := by
  obtain ⟨n,d,h⟩ := low_after p b c
  rwa [reads h]

end Return.Track

/- Supply a second, much slower, label. Every finite set labels
   arbitrarily long intervals arbitrarily far out. The fast clock
   still has bounded ranks on a suitable subinterval. -/
open Set Function
open scoped Classical
namespace Return.Track
variable {i j k l m n r : ℕ} {t u v : ℤ} {F U : Set ℕ}

def centre : ℕ → ℤ
  | 0 => 0
  | n+1 => centre n + n + n + 2

def region (n : ℕ) (t : ℤ) := centre n - n ≤ t ∧ t ≤ centre n + n

theorem lower (n : ℕ) : (n : ℤ) ≤ centre n - n := by
  induction n with
  | zero => rw [centre];omega
  | succ n ih => rw [centre];omega

theorem increasing : Monotone (fun n : ℕ => centre n - n) :=
  monotone_nat_of_le_succ fun n => by rw [show centre (n+1) = centre n + n + n + 2 from rfl];omega

theorem disjoint (h : n < m) (a : region n t) (b : region m t) : False := by
  have e : centre (n+1) - (n+1:ℕ) ≤ centre m - m := increasing h
  rw [show centre (n+1) = centre n + n + n + 2 from rfl] at e
  unfold region at a b
  omega

theorem unique_tag (a : region n t) (b : region m t) : n = m :=
  le_antisymm (le_of_not_gt fun h => disjoint h b a) (le_of_not_gt fun h => disjoint h a b)

def name := Denumerable.eqv (Finset ℕ)
noncomputable def label (t : ℤ) : Finset ℕ :=
  if h : ∃ n, n ≤ t.natAbs ∧ region n t then
    name.symm (Nat.unpair (Nat.find h)).1
  else ∅

theorem written (a : region n t) : label t = name.symm (Nat.unpair n).1 := by
  have v := lower n
  have h : ∃ m, m ≤ t.natAbs ∧ region m t := ⟨n,by have := a.1;omega,a⟩
  rw [label,dif_pos h,unique_tag (Nat.find_spec h).2 a]

theorem long_label (s : Finset ℕ) (k b : ℕ) :
    ∃ t : ℤ, k ≤ t ∧ ∀ u : ℤ, t ≤ u → u ≤ t + b → label u = s := by
  let n := Nat.pair (name s) (k+b)
  have q : k + b ≤ n := Nat.right_le_pair _ _
  have h := lower n
  refine ⟨centre n - n,by omega,fun u a d => ?_⟩
  rw [written (show region n u from ⟨a,by omega⟩)]
  dsimp only [n]
  rw [Nat.unpair_pair,Equiv.symm_apply_apply]

def around (t : ℤ) (r : ℕ) (u : ℤ) := t - r ≤ u ∧ u ≤ t + r

theorem corridor (s : Finset ℕ) (k r : ℕ) :
    ∃ t : ℤ, ∀ u : ℤ, around t r u → k ≤ u ∧ label u = s ∧ rank u < 2*r+1 := by
  let m := 2*r+1
  obtain ⟨l,b,h⟩ := long_label s k (delay m + m)
  obtain ⟨v,a,c,f⟩ := appears m l
  have p : m = 2*r+1 := rfl
  refine ⟨v+r+1,fun u z => ?_⟩
  unfold around at z
  exact ⟨by omega,h u (by omega) (by omega),by rw [←p];exact low_block f (by omega) (by omega)⟩

end Return.Track

namespace Return.Track
def subject (n : ℕ) := name.symm (Nat.unpair n).1
def challenge (n : ℕ) := (Nat.unpair n).2

def testPulse : ℕ → ℤ → Bool
  | 0,t => decide (t%2=1)
  | n+1,t => decide (t%2=0) && testPulse n (t/2)

theorem test_pulse (n : ℕ) (t : ℤ) : testPulse n t = true ↔ pulse n t := by
  induction n generalizing t with
  | zero => simp [testPulse,pulse]
  | succ n ih => simp only [pulse,testPulse,Bool.and_eq_true,decide_eq_true_eq,ih]

def clock (t : ℤ) : ℕ :=
  ((List.range t.natAbs).find? fun n => testPulse n t).getD 0

theorem clock_correct (t : ℤ) : clock t = rank t := by
  unfold clock
  cases p : (List.range t.natAbs).find? (fun n => testPulse n t) with
  | some n => exact (reads ((test_pulse _ _).mp (List.find?_some (p:=fun n => testPulse n t) p))).symm
  | none =>
    have u : ¬∃ n, n < t.natAbs ∧ pulse n t :=
      fun ⟨n,b,q⟩ => (List.find?_eq_none.mp p) n (List.mem_range.mpr b)
        ((test_pulse ..).mpr q)
    rw [rank,dif_neg u];rfl

def checkRegion (n : ℕ) (t : ℤ) : Bool := decide (centre n - n ≤ t ∧ t ≤ centre n + n)

def ticket (t : ℤ) : Finset ℕ :=
  match (List.range (t.natAbs+1)).find? fun n => checkRegion n t with
  | some n => name.symm (Nat.unpair n).1
  | none => ∅

theorem check_region (n : ℕ) (t : ℤ) : checkRegion n t = true ↔ region n t :=
  by simp [checkRegion,region]

theorem ticket_correct (t : ℤ) : ticket t = label t := by
  unfold ticket
  cases p : (List.range (t.natAbs+1)).find? (fun n => checkRegion n t) with
  | some n => exact (written ((check_region _ _).mp (List.find?_some (p:=fun n => checkRegion n t) p))).symm
  | none =>
    have u : ¬∃ n, n ≤ t.natAbs ∧ region n t :=
      fun ⟨n,b,q⟩ => (List.find?_eq_none.mp p) n (List.mem_range.mpr (Nat.lt_succ_of_le b))
        ((check_region ..).mpr q)
    rw [label,dif_neg u]
end Return.Track

namespace Return.Rates
open Track
variable {i j k m n r : ℕ} {l p t u v : ℤ} {F U : Set ℕ}

abbrev Budget := ℕ → ℕ
abbrev Script := ℕ → ℤ → ℕ
abbrev Entry := ℤ × ℕ
def respects (B : Budget) (M : Script) := ∀ i, Periodic (M i) (B i : ℤ)

def jump : ℕ → ℤ
  | 0 => 1
  | n+1 => 2 * jump n

theorem positive (n : ℕ) : 0 < jump n := by
  induction n with
  | zero => exact Int.zero_lt_one
  | succ n ih => rw [jump];omega

theorem below (a : pulse n t) (h : n < k) : pulse n (t + jump k) := by
  induction n generalizing k t with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      rw [pulse] at a
      rw [pulse,jump];omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [pulse] at a
      rw [pulse,jump]
      refine ⟨by omega,?_⟩
      rw [show (t+2*jump k)/2=t/2+jump k by omega]
      exact ih a.2 (by omega)

theorem above (a : pulse n t) (h : k < n) : pulse k (t+jump k) ∧ pulse k (t-jump k) := by
  induction k generalizing n t with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [pulse] at a
      simp only [pulse,jump];omega
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [pulse] at a
      have r := ih a.2 (by omega)
      simp only [pulse,jump]
      rw [show (t+2*jump k)/2=t/2+jump k by omega,
          show (t-2*jump k)/2=t/2-jump k by omega]
      exact ⟨⟨by omega,r.1⟩,by omega,r.2⟩

theorem identified (a : pulse (2*i) t) (b : pulse (2*j+1) (t+jump (2*n))) : i = n := by
  rcases lt_trichotomy (2*i) (2*n) with h|h|h
  · have e := Track.unique (below a h) b
    omega
  · omega
  have e := Track.unique (above a h).1 b
  omega

theorem has_rank (z : t ≠ 0) : ∃ k, pulse k t := by
  suffices ∀ b, ∀ v : ℤ, v.natAbs ≤ b → v ≠ 0 → ∃ k, pulse k v from
    this _ _ le_rfl z
  intro b
  induction b with
  | zero => intro v h nz;omega
  | succ b ih =>
    intro v h nz
    by_cases a : v%2=1
    · exact ⟨0,a⟩
    obtain ⟨k,p⟩ := ih (v/2) (by omega) (by omega)
    exact ⟨k+1,by rw [pulse];exact ⟨by omega,p⟩⟩

theorem no_late (f : F.Finite) : ∃ m, ∀ i > m, i ∉ F := by
  obtain ⟨m,h⟩ := f.bddAbove
  exact ⟨m,fun _ t a => t.not_le (h a)⟩

theorem reduce_offset (t u : ℤ) (a : 0 ≤ t%p+u) (b : t%p+u < p) :
    (t+u)%p = t%p+u :=
  (Int.emod_add_emod _ _ _).symm.trans (Int.emod_eq_of_lt a b)

theorem rolled (t u : ℤ) (a : p ≤ t%p+u) (b : t%p+u < 2*p) :
    (t+u)%p = t%p+u-p := by
  have y : (t%p+u-p+p)%p = (t%p+u-p)%p := by simp
  rw [sub_add_cancel] at y
  exact (Int.emod_add_emod ..).symm.trans
    (y.trans (Int.emod_eq_of_lt (by omega) (by omega)))

def window (F : Set ℕ) (r : ℕ) : Set Entry := Icc (-(r:ℤ)) r ×ˢ F

theorem finite_window (h : F.Finite) (r : ℕ) : (window F r).Finite :=
  (finite_Icc ..).prod h

abbrev Picture (F : Set ℕ) (r : ℕ) := (window F r) → Prop
def signal (w : Picture F r) (t : ℤ) :=
  ∃ j : ℕ, ∃ h : (t,j) ∈ window F r, w ⟨(t,j),h⟩

variable {f : Finset ℕ}
abbrev View := Finset Entry
abbrev Choices := Finset View

def rect (f : Finset ℕ) (r : ℕ) : View :=
  (Finset.Icc (-(r:ℤ)) r) ×ˢ f

theorem in_rect (e : Entry) : e ∈ rect f r ↔ e ∈ window (↑f : Set ℕ) r := by
  rw [rect,Finset.mem_product];simp [window]

open scoped Classical

noncomputable def code (w : Picture (↑f : Set ℕ) r) : View :=
  (rect f r).filter fun e => ∃ h : e ∈ window (↑f : Set ℕ) r, w ⟨e,h⟩

theorem in_code (w : Picture (↑f : Set ℕ) r) (e : Entry) :
    e ∈ code w ↔ ∃ h : e ∈ window (↑f : Set ℕ) r, w ⟨e,h⟩ :=
  (Finset.mem_filter ..).trans ⟨And.right,
    fun z => ⟨(in_rect e).mpr z.choose,z⟩⟩

theorem code_one : Injective (code (f:=f) (r:=r)) := by
  intro w v d
  funext e
  have a := in_code w e.val
  rw [d,in_code] at a
  exact propext ⟨fun z => (a.mpr ⟨e.property,z⟩).choose_spec,
    fun z => (a.mp ⟨e.property,z⟩).choose_spec⟩

theorem list_all (V : Picture (↑f : Set ℕ) r → Prop) :
    ∃ D : Choices, ∀ w, code w ∈ D ↔ V w := by
  letI : Finite (window (↑f : Set ℕ) r) := (finite_window f.finite_toSet _).to_subtype
  let s := (toFinite {w | V w}).image code
  refine ⟨s.toFinset,fun w => s.mem_toFinset.trans ?_⟩
  exact ⟨fun ⟨_,h,b⟩ => code_one b ▸ h,fun h => ⟨w,h,rfl⟩⟩

end Return.Rates

#print axioms Return.Shared.sum_stock
#print axioms Return.Modal.gathers
#print axioms Return.Controls.on_label
#print axioms Return.Controls.picks_outside
#print axioms Return.Track.unique
#print axioms Return.Track.appears
#print axioms Return.Track.low_after
#print axioms Return.Track.positive_rank
#print axioms Return.Track.bounded_rank
#print axioms Return.Track.reads
#print axioms Return.Track.bounded_gaps
#print axioms Return.Track.low_block
#print axioms Return.Track.lower
#print axioms Return.Track.increasing
#print axioms Return.Track.disjoint
#print axioms Return.Track.unique_tag
#print axioms Return.Track.written
#print axioms Return.Track.long_label
#print axioms Return.Track.corridor
#print axioms Return.Track.test_pulse
#print axioms Return.Track.clock_correct
#print axioms Return.Track.check_region
#print axioms Return.Track.ticket_correct
#print axioms Return.Rates.positive
#print axioms Return.Rates.below
#print axioms Return.Rates.above
#print axioms Return.Rates.identified
#print axioms Return.Rates.has_rank
#print axioms Return.Rates.no_late
#print axioms Return.Rates.reduce_offset
#print axioms Return.Rates.rolled
#print axioms Return.Rates.finite_window
#print axioms Return.Rates.in_rect
#print axioms Return.Rates.in_code
#print axioms Return.Rates.code_one
#print axioms Return.Rates.list_all
