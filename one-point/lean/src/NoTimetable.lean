import Visits
import CompactTests

/-!
No timetable for pointwise recurrence.

The result concerns the stronger requirement of eventual hits in every
block. An individual partition into two sets is a separate question.
-/
namespace Blue
open Set

def Fast (h : ℕ) (w : Word) :=
  ∀ a : ℕ, ∃ t, a ≤ t ∧ t ≤ a + h ∧ w t = true

def TestsAt (h : ℕ) : Tests :=
  {S | ∃ w, Uniform w ∧ w 0 = true ∧ Fast h w ∧ S = {t | 0 < t ∧ w t = true}}

/-- Uniform gap bound across ALL choices of an infinite selection.
Only positive days belong to a test. -/
theorem selected : ∃ (A : Set ℕ) (D : Scale) (h : ℕ), 0 ∉ A ∧ Pointwise A ∧
    ∀ J, Unbounded J → ∃ S ∈ TestsAt h, ∀ t ∈ A ∩ S, ∃ k ∈ J, D.region k t := by
  classical
  obtain ⟨Z,g⟩ := guards_exist
  obtain ⟨D,v⟩ := Scale.ample_exists g
  refine ⟨D.blue Z,D,2*D.p 1,fun p => (Nat.lt_irrefl _ p.1),recurrence g,?_⟩
  intro J u
  let s := fun i => decide (i ∈ J)
  have w : ∀ n, ∃ k ≥ n, s k = true := by
    intro n
    obtain ⟨k,f,l⟩ := u n
    exact ⟨k,l,decide_eq_true f⟩
  let z := D.lamp Z s
  refine ⟨{t | 0 < t ∧ z t = true},⟨z,D.uniform g v w,D.lamp_starts _ _,D.gap v s,rfl⟩,?_⟩
  rintro t ⟨a,_,p⟩
  obtain ⟨k,r,l⟩ := D.confined a p
  exact ⟨k,of_decide_eq_true r,l⟩

theorem actual {h : ℕ} : TestsAt h ⊆ central := by
  rintro S ⟨w,g,o,_,rfl⟩
  exact Orbit.positive g o

/-- Indices of special intervals can be chosen after the purported
deadlines are known. The interval starting at p(f n+1) is beyond the
nth chosen special interval, before the next one. -/
theorem evade (D : Scale) (d : ℕ → ℕ) :
    ∃ J, Unbounded J ∧ ∀ n, ∃ j ≥ n, ∀ i, j ≤ i → i < d j → ∀ k ∈ J, ¬D.region k i := by
  obtain ⟨f,_,e⟩ := chain 0 (fun _ a b => a < b ∧ d (D.p (a+1)) ≤ b)
    (fun _ a => ⟨a+1+d (D.p (a+1)),by omega,by omega⟩)
  have p := strictMono_nat_of_lt_succ (f:=f) (fun i => (e i).1)
  refine ⟨Set.range f,fun n => ⟨f n,mem_range_self n,p.id_le n⟩,fun n => ?_⟩
  have h := p.id_le n
  have w := D.strict.id_le (f n+1)
  refine ⟨D.p (f n+1),by omega,?_⟩
  rintro i l u _ ⟨k,rfl⟩ ⟨a,b⟩
  rcases le_or_lt k n with y|y
  · have z := D.strict.monotone (p.monotone y)
    have j := D.longer (f n)
    omega
  · have z := p.monotone (show n+1 ≤ k from y)
    have j := (e n).2
    have v := D.strict.id_le (f k)
    omega

theorem no_bound : ∃ (A : Set ℕ) (h : ℕ), 0 ∉ A ∧ Pointwise A ∧
    ¬Bound A (TestsAt h) := by
  obtain ⟨A,D,h,o,p,w⟩ := selected
  refine ⟨A,h,o,p,?_⟩
  rintro ⟨d,f⟩
  obtain ⟨J,u,y⟩ := evade D d
  obtain ⟨S,t,r⟩ := w J u
  obtain ⟨n,v⟩ := f S t
  obtain ⟨j,l,q⟩ := y n
  obtain ⟨i,a,m,b⟩ := v j l
  obtain ⟨k,g,z⟩ := r i a
  exact q i m b k g z

theorem no_timetable :
    ∃ A, 0 ∉ A ∧ Pointwise A ∧ ¬Timetable A central := by
  obtain ⟨A,_,o,p,g⟩ := no_bound
  refine ⟨A,o,p,fun u => g ?_⟩
  obtain ⟨d,w⟩ := iff_bound.mp u
  exact ⟨d,fun S t => w S (actual t)⟩

/-- For every division of the days, one infinite selection of whole
blocks leaves a set which fails pointwise recurrence. -/
theorem no_all_selections :
    ∃ A, 0 ∉ A ∧ Pointwise A ∧ ∀ b, b 0 = 0 → StrictMono b →
      ∃ J, Unbounded J ∧ ¬Pointwise (Select A b J) := by
  obtain ⟨A,o,p,e⟩ := no_timetable
  refine ⟨A,o,p,fun b u v => ?_⟩
  by_contra! q
  exact e ⟨b,u,v,all_selections.mpr (fun J h => direct.mp (q J h))⟩

end Blue

#print axioms Blue.selected
#print axioms Blue.actual
#print axioms Blue.evade
#print axioms Blue.no_bound
#print axioms Blue.no_timetable
#print axioms Blue.no_all_selections
