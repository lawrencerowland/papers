import Instruments
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/- A test may inspect the ENTIRE record under one arbitrary finite
   reader. A product of readers is a finite reader again. The resulting
   language is closed under all finite Boolean operations. -/
open TheoremIV Bearer Finset
open scoped Classical
namespace Trays
namespace FiniteReaders
open Instruments
variable {V W X D : Type} {f : D → W → X → V}
  {here : W} {i : D} {w : W} {P : Property (Option D) W}

def Allowed (f : D → W → X → V) (P : Property (Option D) W) :=
  ∃ (K : Type) (_ : Fintype K) (c : V → K), Admit (plus (glass f c)) P

def Isolates (f : D → W → X → V) (i : D) (w : W) :=
  ∃ (K : Type) (_ : Fintype K) (c : V → K),
    ∀ j v, glass f c j v = glass f c i w → f j v = f i w

def Passes (f : D → W → X → V) (here : W) :=
  ∀ (K : Type) (_ : Fintype K) (c : V → K) (i : D) (w : W),
    Flag (installation D here) (plus (glass f c)) (some i) w

theorem sub (h : Allowed f P) : Admit (plus f) P := by
  obtain ⟨K,_,c,ad⟩ := h
  intro i w j v eq
  apply ad
  cases i <;> cases j <;> simp [plus] at eq ⊢
  exact congrArg (fun u => c ∘ u) eq

theorem neg (f : D → W → X → V) : Complements (Allowed f) := by
  rintro P ⟨K,t,c,ad⟩
  exact ⟨K,t,c,fun i w j v e => not_congr (ad i w j v e)⟩

theorem meet (f : D → W → X → V) : Meetings (Allowed f) := by
  rintro P R ⟨K,t,c,ad⟩ ⟨L,u,d,bd⟩
  letI := t
  letI := u
  let e := fun v => (c v,d v)
  refine ⟨K × L,inferInstance,e,?_⟩
  intro i w j v h
  refine and_congr (ad i w j v ?_) (bd i w j v ?_)
  · cases i <;> cases j <;> simp [plus] at h ⊢
    exact congrArg (fun r x => (r x).1) h
  · cases i <;> cases j <;> simp [plus] at h ⊢
    exact congrArg (fun r x => (r x).2) h

theorem separates {i : D} {w : W} {j : Option D} {v : W}
    (same : ∀ R, Allowed f R → R (some i) w → R j v) :
    plus f j v = plus f (some i) w := by
  have test (c : V → Bool) : plus (glass f c) j v = plus (glass f c) (some i) w :=
    same _ ⟨Bool,inferInstance,c,tests _ (fun t => t = plus (glass f c) (some i) w)⟩ rfl
  cases j with
  | none => exact (Option.noConfusion (test (fun _ => false)))
  | some k =>
    apply congrArg some
    funext x
    exact of_decide_eq_true (show decide (f k v x = f i w x) = true from
      (congrFun (Option.some.inj (test (fun z => decide (z = f i w x)))) x).trans
        (decide_eq_true rfl))

theorem essence (here : W) :
    HasEssence (installation D here) (Allowed f) (some i) w ↔ Isolates f i w := by
  constructor
  · rintro ⟨P,⟨K,t,c,ad⟩,p,all⟩
    refine ⟨K,t,c,?_⟩
    intro j v eq
    have pj := (ad (some j) v (some i) w (congrArg some eq)).mpr p
    exact Option.some.inj (separates (j:=some j) (v:=v) (f:=f) (i:=i) (w:=w)
      (fun R b y => all R b y v trivial _ trivial pj))
  · rintro ⟨K,t,c,k⟩
    let Q := plus (glass f c)
    refine ⟨Point Q (Q (some i) w),⟨K,t,c,tests _ _⟩,rfl,?_⟩
    intro R b y v _ j _ e
    cases j with
    | none => cases e
    | some a => exact (sub b (some a) v (some i) w (congrArg some (k a v (Option.some.inj e)))).mpr y

theorem criterion (here : W) :
    Scott (installation D here) (Allowed f) (some i) w ↔
    (Isolates f i w → Flag (installation D here) (plus f) (some i) w) := by
  constructor
  · intro s a
    obtain ⟨P,b,e⟩ := (essence here).mpr a
    rw [direct]
    intro v h
    obtain ⟨j,r,p⟩ := s P b e v h
    exact ⟨j,r,separates (fun R k y => e.2 R k y v h j r p)⟩
  · intro k P b e v h
    obtain ⟨j,r,p⟩ := (direct ..).mp (k ((essence here).mp ⟨P,b,e⟩)) v h
    exact ⟨j,r,(sub b _ _ _ _ p).mpr e.1⟩

theorem finite_range (S : Finset V) (k : ∀ x, f i w x ∈ S) : Isolates f i w := by
  let c := fun a : V => if h : a ∈ S then some (⟨a,h⟩ : ↥S) else none
  refine ⟨Option ↥S,inferInstance,c,?_⟩
  intro j v m
  funext x
  have e : c (f j v x) = c (f i w x) := congrFun m x
  by_cases a : f j v x ∈ S
  · simpa [c,a,k x,Subtype.ext_iff] using e
  simp [c,a,k x] at e

theorem actual_matches (h : Passes f here) (x : Option D) (u : W)
    (b : Allowed f P) (p : P x u) (v : W) : ∃ j, P j v := by
  obtain ⟨K,t,c,ad⟩ := b
  cases x with
  | none => exact ⟨none,(ad _ v none u rfl).mpr p⟩
  | some l =>
    obtain ⟨j,e⟩ := (recurs_iff ..).mp (h K t c l u) v
    exact ⟨some j,(ad (some j) v (some l) u (congrArg some e)).mpr p⟩

theorem all_pass (h : Passes f here) (x : Option D) (u : W) :
    Scott (installation D here) (Allowed f) x u := by
  intro P ad e v _
  obtain ⟨j,m⟩ := actual_matches h x u ad e.1 v
  exact ⟨j,trivial,m⟩

theorem no_essences (h : Passes f here) (r : Fail f here) (i : D) (w : W) :
    ¬HasEssence (installation D here) (Allowed f) (some i) w :=
  fun a => r i w ((criterion here).mp (all_pass h _ _) ((essence here).mp a))

theorem vote (h : Passes f here) :
    Six (installation D here) (Allowed f) ∧ ∀ i w,
      Elected (installation D here) (Allowed f) i w ↔ i = none := by
  constructor
  · refine ⟨fun _ _ _ _ _ a b => And.intro a b,fun _ _ _ => Iff.rfl,
      fun _ _ _ p _ _ => p,⟨?_,fun _ => all_pass h _ _⟩,?_,fun _ _ _ => trivial⟩
    · exact ⟨Unit,inferInstance,fun _ => (),fun _ _ _ _ _ =>
        iff_of_true (all_pass h _ _) (all_pass h _ _)⟩
    exact fun _ _ _ _ _ p e => e here trivial none trivial p
  · intro x w
    constructor
    · intro e
      let P : Property (Option D) W := fun a _ => a = none
      apply e P _ rfl
      refine ⟨Unit,inferInstance,fun _ => (),?_⟩
      intro i v j t eq
      cases i <;> cases j <;> simp [plus,P] at eq ⊢
    · rintro rfl R b p
      exact (sub b none w none here rfl).mpr p

end FiniteReaders
end Trays

#print axioms Trays.FiniteReaders.sub
#print axioms Trays.FiniteReaders.neg
#print axioms Trays.FiniteReaders.meet
#print axioms Trays.FiniteReaders.separates
#print axioms Trays.FiniteReaders.essence
#print axioms Trays.FiniteReaders.criterion
#print axioms Trays.FiniteReaders.finite_range
#print axioms Trays.FiniteReaders.actual_matches
#print axioms Trays.FiniteReaders.all_pass
#print axioms Trays.FiniteReaders.no_essences
#print axioms Trays.FiniteReaders.vote
