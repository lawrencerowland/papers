import Boundary
open Set Function
namespace DayZero
variable {n m k l b t i j r s u v p q a d h z : ℕ}

open Mark

open TopologicalSpace Topology

/- Question 6.5 of the preprint arXiv:2408.12785v3.
   This interface takes actual positive integers and explicitly
   requires each positive orbit to be dense. -/

abbrev Time := {t : ℕ // 0 < t}

def advance (A : Set Time) (n : Time) :=
  {t : Time | (⟨n.val + t.val, add_pos n.property t.property⟩ : Time) ∈ A}

def allDense (E : Type) [MetricSpace E] (T : E → E) :=
  ∀ x, Dense (range fun t : Time => T^[t.val] x)

def centralReturns (A : Set Time) :=
  ∃ (E : Type) (_ : MetricSpace E) (_ : CompactSpace E) (T : E → E),
    Continuous T ∧ allDense E T ∧ ∃ (x : E) (U : Set E), IsOpen U ∧ x ∈ U ∧
      ∀ t : Time, T^[t.val] x ∈ U → t ∈ A

def pointwise (A : Set Time) :=
  ∀ (E : Type) [MetricSpace E] [CompactSpace E] (T : E → E),
    Continuous T → allDense E T → ∀ (x : E) (U : Set E), IsOpen U → x ∈ U →
      ∃ t ∈ A, T^[t.val] x ∈ U

def sumFamily (F G : Set (Set Time)) :=
  {A | {n | advance A n ∈ G} ∈ F}

def C := {A | centralReturns A}
def R := {A | pointwise A}
def A := {t : Time | t.val ∈ redDays}

theorem interface {E : Type} [MetricSpace E] (T : E → E) : allDense E T ↔ Minimal T := by
  constructor
  · intro a x U e v
    obtain ⟨_,h,t,rfl⟩ := dense_iff_inter_open.mp (a x) _ e v
    exact ⟨t.val-1,by rw [Nat.sub_add_cancel t.property];exact h⟩
  intro a x
  apply dense_iff_inter_open.mpr
  intro U e v
  obtain ⟨n,h⟩ := a x U e v
  exact ⟨_,h,⟨n+1,Nat.succ_pos n⟩,rfl⟩

theorem advanced (n : Time) : centralReturns (advance A n) := by
  obtain ⟨V,v,h,_,p⟩ := prepared n.property
  letI : MetricSpace Point := metrizableSpaceMetric Point
  exact ⟨Point,inferInstance,inferInstance,step,step_cont,(interface _).mpr every_orbit,
    here n.val n.property,V,v,h,fun t b => (p _ t.property b).2⟩

theorem original_fails : ¬centralReturns A := by
  rintro ⟨E,metric,compactE,T,f,l,x,U,h,e,g⟩
  apply misses
  exact ⟨E,inferInstance,inferInstance,inferInstance,T,f,(interface _).mp l,x,U,h,e,
    fun t p m => g ⟨t,p⟩ m⟩

theorem extreme : ∃ A : Set Time, (∀ n : Time, centralReturns (advance A n)) ∧
    ¬ centralReturns A := ⟨A,advanced,original_fails⟩

theorem answer : A ∈ sumFamily C C ∧ A ∉ C := by
  refine ⟨?_,original_fails⟩
  letI : MetricSpace Point := metrizableSpaceMetric Point
  exact ⟨Point,inferInstance,inferInstance,step,step_cont,(interface _).mpr every_orbit,
    original,univ,isOpen_univ,mem_univ _,fun t _ => advanced t⟩

theorem unequal : C ≠ sumFamily C C := fun e => answer.2 (e.symm ▸ answer.1)

theorem dual (B : Set Time) : pointwise (Bᶜ) ↔ ¬centralReturns B := by
  constructor
  · rintro l ⟨E,d,c,T,g,e,x,U,h,p,w⟩
    obtain ⟨t,r,f⟩ := l E T g e x U h p
    exact r (w _ f)
  intro e E d c T g m x U h p
  by_contra t
  exact e ⟨E,d,c,T,g,m,x,U,h,p,fun n f => by_contra fun z => t ⟨n,z,f⟩⟩

theorem nowhere (n : Time) : ¬ pointwise (advance Aᶜ n) := by
  have w : advance Aᶜ n = (advance A n)ᶜ := rfl
  rw [w,dual]
  exact not_not.mpr (advanced n)

theorem dual_answer : Aᶜ ∈ R ∧ Aᶜ ∉ sumFamily R R := by
  refine ⟨(dual A).mpr original_fails,?_⟩
  intro h
  letI : MetricSpace Point := metrizableSpaceMetric Point
  obtain ⟨t,y,_⟩ := h Point step step_cont ((interface _).mpr every_orbit)
    original univ isOpen_univ (mem_univ _)
  exact nowhere t y

end DayZero

#print axioms DayZero.interface
#print axioms DayZero.advanced
#print axioms DayZero.original_fails
#print axioms DayZero.extreme
#print axioms DayZero.answer
#print axioms DayZero.unequal
#print axioms DayZero.dual
#print axioms DayZero.nowhere
#print axioms DayZero.dual_answer
