import Counterexample

/- A second interface. Time is now an actual positive integer.
   Use a metric space, dense ranges of positive powers and
   closed integer intervals in the statements. -/
open Set Function
namespace ThickTimes

variable {n m k l b t i j r s u v p q a d : ℕ}
variable {X Y Z : Word} {c : Bool}
variable {A S B H J : Set ℕ}
open TopologicalSpace Topology

namespace Positive

abbrev Time := {n : ℕ // 0 < n}

def day (n : ℕ) : Time := ⟨n+1,Nat.succ_pos _⟩

def always (E : Type) [MetricSpace E] (T : E → E) :=
  ∀ x, Dense (range fun t : Time => T^[t.val] x)

def long (H : Set Time) :=
  ∀ k : ℕ, ∃ n : Time, ∀ j : Time, n.val ≤ j.val → j.val ≤ n.val+k → j ∈ H

def often (S : Set Time) :=
  ∃ k : ℕ, ∀ n : Time, ∃ j ∈ S, n.val ≤ j.val ∧ j.val ≤ n.val+k

def dT (A : Set Time) :=
  ∀ (E : Type) [MetricSpace E] [CompactSpace E] (T : E → E),
    Continuous T → always E T → ∀ x U, IsOpen U → U.Nonempty →
      ∃ t ∈ A, T^[t.val] x ∈ U

def dS (S : Set Time) :=
  ∃ (E : Type) (_ : MetricSpace E) (_ : CompactSpace E) (T : E → E),
    Continuous T ∧ always E T ∧ ∃ x U, IsOpen U ∧ U.Nonempty ∧
      ∀ t : Time, T^[t.val] x ∈ U → t ∈ S

def robust (F : Set (Set Time)) :=
  ∀ S, dS S → ∃ B ∈ F, often (S ∩ B)

def form (A : Set Time) :=
  ∃ (F : Set (Set Time)) (H : Set Time → Set Time),
    F.Countable ∧ robust F ∧ (∀ B ∈ F, long (H B)) ∧ A = ⋃ B ∈ F, B ∩ H B

def actual := day '' target

theorem day_one : Injective day := by
  intro i j h
  exact Nat.succ.inj (congrArg Subtype.val h)

theorem all_days : Surjective day := by
  rintro ⟨n,h⟩
  exact ⟨n-1,Subtype.ext (Nat.sub_add_cancel h)⟩

theorem shift_long {H : Set Time} (h : long H) : Thick (day ⁻¹' H) := by
  intro k
  obtain ⟨t,y⟩ := h k
  obtain ⟨v,rfl⟩ := all_days t
  refine ⟨v,fun j e => y (day (v+j)) ?_ ?_⟩ <;> simp only [day] <;> omega

theorem shift_often {S : Set Time} (h : often S) : Syndetic (day ⁻¹' S) := by
  obtain ⟨k,p⟩ := h
  refine ⟨k+1,fun t => ?_⟩
  obtain ⟨v,u,a,d⟩ := p (day t)
  obtain ⟨w,rfl⟩ := all_days v
  simp only [day] at a d
  exact ⟨w,by omega,by omega,u⟩

theorem no_loss {E : Type} [MetricSpace E] {T : E → E} : always E T ↔ Minimal T := by
  constructor
  · intro a x U e v
    obtain ⟨_,h,t,rfl⟩ := dense_iff_inter_open.mp (a x) U e v
    obtain ⟨i,rfl⟩ := all_days t
    exact ⟨i,h⟩
  intro a x
  apply dense_iff_inter_open.mpr
  intro U e v
  obtain ⟨n,h⟩ := a x U e v
  exact ⟨_,h,day n,rfl⟩

theorem actual_thick : dT actual := by
  intro E _ _ T c a x U e v
  obtain ⟨n,h,g⟩ := thick_target E T c (no_loss.mp a) x U e v
  exact ⟨day n,mem_image_of_mem _ h,g⟩

theorem cannot_have_form : ¬ form actual := by
  rintro ⟨F,H,k,p,h,e⟩
  let f := fun B : Set Time => day ⁻¹' B
  have a : permitted target (f '' F) := by
    rintro _ ⟨B,b,rfl⟩
    refine ⟨day ⁻¹' H B,shift_long (h B b),fun t q => ?_⟩
    have z : day t ∈ actual := by
      rw [e]
      exact mem_iUnion₂.mpr ⟨B,b,q.1,q.2⟩
    obtain ⟨i,y,v⟩ := z
    exact day_one v ▸ y
  obtain ⟨x,_,w⟩ := shared_counter (k.image f) a
  letI : MetricSpace Point := metrizableSpaceMetric Point
  let S := {t : Time | step^[t.val] x ∈ one}
  have g : dS S :=
    ⟨Point,inferInstance,inferInstance,step,step_cont,no_loss.mpr every_orbit,x,one,
      one_open,one_exists,fun _ l => l⟩
  obtain ⟨B,b,o⟩ := p S g
  exact w (f B) (mem_image_of_mem f b) (shift_often o)

theorem answer : ∃ A : Set Time, dT A ∧ ¬form A :=
  ⟨actual,actual_thick,cannot_have_form⟩

end Positive
end ThickTimes

/- The obstruction is hereditary. Every countable robust
   family includes a member with bounded gaps outside the target.
   Nevertheless the target splits into countably many disjoint
   dynamically thick sets. -/
open Set Function
namespace ThickTimes

variable {n m k l b t i j r s u v p q a d : ℕ}
variable {X Y Z : Word} {c : Bool}
variable {A S B H J : Set ℕ}
open TopologicalSpace Topology
variable {F : Set (Set ℕ)}

theorem outside (e : F.Countable) (h : Robust F) :
    ∃ B ∈ F, Syndetic (B \ target) := by
  by_contra y
  apply no_list e _ h
  intro B b
  refine ⟨(B \ target)ᶜ,empty_runs (fun a => y ⟨B,b,a⟩),?_⟩
  intro i v
  exact by_contra fun a => v.2 ⟨v.1,a⟩

theorem hereditary (a : A ⊆ target) (e : F.Countable) : ¬Represents A F := by
  intro p
  apply no_list e _ p.1
  intro B b
  obtain ⟨H,h,g⟩ := included p B b
  exact ⟨H,h,g.trans a⟩

def portion (n : ℕ) := part {k | (Nat.unpair k).1 = n}

theorem parts : (∀ n, DynamicallyThick (portion n)) ∧
    Pairwise (fun n m => Disjoint (portion n) (portion m)) ∧
    (⋃ n, portion n) = target := by
  refine ⟨fun n => thick_parts (fun k => ⟨Nat.pair n k,Nat.right_le_pair _ _,?_⟩),?_,?_⟩
  · simp
  · intro n m d
    exact disjoint_left.mpr fun _ y z => d (Eq.trans (Eq.symm y.2) z.2)
  ext t
  rw [mem_iUnion]
  exact ⟨fun ⟨_,e⟩ => e.1,fun a => ⟨_,a,rfl⟩⟩

theorem separation :
    ∃ A, DynamicallyThick A ∧ (∀ n, DynamicallyThick (portion n)) ∧
      Pairwise (fun n m => Disjoint (portion n) (portion m)) ∧
      (⋃ n, portion n) = A ∧ CompactDescription A ∧
      ∀ B ⊆ A, ∀ F : Set (Set ℕ), F.Countable → ¬Represents B F :=
  ⟨target,thick_target,parts.1,parts.2.1,parts.2.2,compact_description,
    fun _ a _ h => hereditary a h⟩

end ThickTimes

#print axioms ThickTimes.Positive.day_one
#print axioms ThickTimes.Positive.all_days
#print axioms ThickTimes.Positive.shift_long
#print axioms ThickTimes.Positive.shift_often
#print axioms ThickTimes.Positive.no_loss
#print axioms ThickTimes.Positive.actual_thick
#print axioms ThickTimes.Positive.cannot_have_form
#print axioms ThickTimes.Positive.answer
#print axioms ThickTimes.outside
#print axioms ThickTimes.hereditary
#print axioms ThickTimes.parts
#print axioms ThickTimes.separation
