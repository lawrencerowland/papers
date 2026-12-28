import Isolation
import Instrument

/- The precise link to the definitions from Whose necessity?
   No assumptions on the number of accessible worlds, the instruments'
   experiments or their raw alphabet. Each world has a finite roster.
   A single extra reference, none, is kept outside the count. -/
open Finset TheoremIV Bearer
open scoped Classical

namespace Trays
namespace Instruments
variable {V W X D C : Type} {q : ℕ}

def glass (f : D → W → X → V) (c : V → C) (i : D) (w : W) : X → C :=
  c ∘ f i w

def plus (f : D → W → X → V) : Option D → W → Option (X → V)
  | none,_ => none
  | some i,w => some (f i w)

def installation (D : Type) (here : W) :=
  At (Everyone (Option D) W) none here

theorem conditions (f : D → W → X → V) (here : W) :
    Six (installation D here) (Admit (plus f)) ∧
    ∀ i w, Elected (installation D here) (Admit (plus f)) i w ↔ i = none := by
  refine ⟨(fixedVote ..).mpr (fun _ => ⟨none,trivial,rfl⟩),?_⟩
  intro i w
  rw [installation,fixedBearer]
  cases i <;> simp [plus]

theorem recurs_iff (f : D → W → X → V) (here : W) (i : D) (w : W) :
    Flag (installation D here) (plus f) (some i) w ↔ ∀ v, ∃ j, f j v = f i w := by
  rw [direct]
  constructor
  · intro h v
    obtain ⟨j,_,e⟩ := h v trivial
    cases j with
    | none => cases e
    | some j => exact ⟨j,Option.some.inj e⟩
  · intro h v _
    obtain ⟨j,e⟩ := h v
    exact ⟨some j,trivial,congrArg some e⟩

def Pass (q : ℕ) (f : D → W → X → V) (here : W) :=
  ∀ (c : V → Fin q) (i : D) (w : W),
    Flag (installation D here) (plus (glass f c)) (some i) w

def Fail (f : D → W → X → V) (here : W) :=
  ∀ (i : D) (w : W), ¬Flag (installation D here) (plus f) (some i) w

noncomputable def catalogue [Fintype D] (f : D → W → X → V) (w : W) :=
  univ.image fun i => f i w

theorem passage [Fintype D] {f : D → W → X → V} {here : W}
    (h : Pass q f here) (w v : W) :
    Covers q (catalogue f w) (catalogue f v) := by
  intro c u hu
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  obtain ⟨j,e⟩ := (recurs_iff _ here i w).mp (h c i w) v
  exact ⟨_,mem_image_of_mem _ (mem_univ j),fun x => congrFun e x⟩

theorem modal_bound [Fintype D] [Nonempty D] (hq : 0 < q)
    {f : D → W → X → V} {here : W}
    (h : Pass q f here) (r : Fail f here) (w : W) :
    (q+1).factorial ≤ 2 * (catalogue f w).card ∧
    (catalogue f w).card ≤ Fintype.card D := by
  refine ⟨worlds_bound (catalogue f) hq w (univ_nonempty.image _) (passage h) ?_,?_⟩
  · intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    by_contra! k
    apply r i w
    apply (recurs_iff ..).mpr
    intro v
    obtain ⟨j,_,e⟩ := mem_image.mp (k v)
    exact ⟨j,e⟩
  · exact card_image_le.trans (le_of_eq card_univ)

/- If the reader can be changed between experiments, a different question
   is obtained. The test for the target's actual value at each experiment
   already suffices, even when all answers are binary. -/
theorem varying (f : D → W → X → V) (here : W) (i : D) (w : W)
    (h : ∀ t : X → V → Bool,
      Flag (installation D here) (plus (fun j v x => t x (f j v x))) (some i) w) :
    Flag (installation D here) (plus f) (some i) w := by
  apply (recurs_iff ..).mpr
  intro v
  obtain ⟨j,e⟩ := (recurs_iff ..).mp (h (fun x a => decide (a = f i w x))) v
  exact ⟨j,funext fun x => by simpa using congrFun e x⟩

/- Admitting every test on the result of ONE glass at a time is a
   different language again. Taking the union can remove all ordinary
   essences. Here even two distinguishable values suffice. -/
def pooled (q : ℕ) (f : D → W → X → V) (P : Property (Option D) W) :=
  ∃ c : V → Fin q, Admit (plus (glass f c)) P

theorem raw_of_all (hq : 2 ≤ q) {u z : X → V}
    (same : ∀ c : V → Fin q, c ∘ z = c ∘ u) : z = u := by
  funext x
  by_contra ne
  let c := fun a : V => if a = z x then (⟨0,by omega⟩ : Fin q) else ⟨1,by omega⟩
  have e : c (z x) = c (u x) := congrFun (same c) x
  have t := congrArg Fin.val e
  simp [c,Ne.symm ne] at t

theorem pooled_empty (hq : 2 ≤ q) {f : D → W → X → V} {here : W}
    (h : Pass q f here) (i : D) (w : W)
    (r : ¬Flag (installation D here) (plus f) (some i) w) :
    ¬HasEssence (installation D here) (pooled q f) (some i) w := by
  rintro ⟨P,⟨c,ad⟩,ess⟩
  apply r
  apply (recurs_iff ..).mpr
  intro v
  obtain ⟨j,e⟩ := (recurs_iff ..).mp (h c i w) v
  have p : P (some j) v := (ad (some j) v (some i) w (congrArg some e)).mpr ess.1
  refine ⟨j,raw_of_all hq ?_⟩
  intro d
  let Q := plus (glass f d)
  have eq : Q (some j) v = Q (some i) w :=
    ess.2 _ ⟨d,tests Q (fun t => t = Q (some i) w)⟩ rfl v trivial _ trivial p
  exact Option.some.inj eq

theorem pooled_vacuous (hq : 2 ≤ q) {f : D → W → X → V} {here : W}
    (h : Pass q f here) (r : Fail f here) (i : D) (w : W) :
    Scott (installation D here) (pooled q f) (some i) w := by
  intro P ad ess
  exact (pooled_empty hq h i w (r i w) ⟨P,ad,ess⟩).elim


theorem pooled_sub {f : D → W → X → V} {P : Property (Option D) W}
    (h : pooled q f P) : Admit (plus f) P := by
  obtain ⟨c,ad⟩ := h
  intro i w j v eq
  apply ad
  cases i <;> cases j <;> simp [plus] at eq ⊢
  exact congrArg (fun u => c ∘ u) eq

theorem finite_meet [Fintype V] (hq : 2 ≤ q) (f : D → W → X → V)
    (A : Property (Option D) W → Prop) (inc : ∀ P, pooled q f P → A P)
    (meet : Meetings A) (i : D) (w : W) :
    ∃ P, A P ∧ P (some i) w ∧ ∀ j v, P j v → plus f j v = plus f (some i) w := by
  let T := fun c : V → Fin q => plus (glass f c)
  have step (L : Finset (V → Fin q)) : ∃ P, A P ∧ P (some i) w ∧
      ∀ j v, P j v → ∀ c ∈ L, T c j v = T c (some i) w := by
    induction L using Finset.induction_on with
    | empty =>
      refine ⟨fun _ _ => True,inc _ ⟨fun _ => ⟨0,by omega⟩,fun _ _ _ _ _ => Iff.rfl⟩,
        trivial,fun _ _ _ _ h => ?_⟩
      simp at h
    | @insert c L _ ih =>
      obtain ⟨P,ap,pi,k⟩ := ih
      have ad := inc _ (show pooled q f (Point (T c) (T c (some i) w)) from
        ⟨c,tests _ _⟩)
      refine ⟨_,meet _ _ ap ad,⟨pi,rfl⟩,?_⟩
      rintro j v ⟨pj,e⟩ d m
      rcases mem_insert.mp m with rfl|md
      · exact e
      · exact k j v pj d md
  obtain ⟨P,h,e,r⟩ := step univ
  refine ⟨P,h,e,?_⟩
  rintro (_|j) v pv
  · have t := r none v pv (fun _ => ⟨0,by omega⟩) (mem_univ _)
    cases t
  · exact congrArg some (raw_of_all hq (fun c => Option.some.inj (r (some j) v pv c (mem_univ _))))

/-- Keeping the bearer fixed across finite conjunctions restores the raw
    verdict. This uses finiteness of the raw alphabet only, not of the
    space of possible settings or of the list of experiments. -/
theorem closing [Fintype V] (hq : 2 ≤ q) (f : D → W → X → V) (here : W)
    (A : Property (Option D) W → Prop) (inc : ∀ P, pooled q f P → A P)
    (ref : ∀ P, A P → Admit (plus f) P) (meet : Meetings A) (i : D) (w : W) :
    Scott (installation D here) A (some i) w ↔
    Flag (installation D here) (plus f) (some i) w := by
  rw [direct]
  constructor
  · intro s
    obtain ⟨P,ad,pi,k⟩ := finite_meet hq f A inc meet i w
    have ess : Essence (installation D here) A P (some i) w := by
      refine ⟨pi,?_⟩
      intro Q aq qi v _ j _ pj
      exact (ref Q aq _ _ _ _ (k j v pj)).mpr qi
    intro v hv
    obtain ⟨j,ej,pj⟩ := s P ad ess v hv
    exact ⟨j,ej,k j v pj⟩
  · intro all P ad ess v hv
    obtain ⟨j,ej,e⟩ := all v hv
    exact ⟨j,ej,(ref P ad _ _ _ _ e).mpr ess.1⟩

theorem no_meets [Fintype V] (hq : 2 ≤ q) {f : D → W → X → V} {here : W}
    (h : Pass q f here) (r : Fail f here) (i : D) :
    ¬Meetings (pooled q f) := by
  intro m
  exact r i here ((closing hq f here (pooled q f) (fun _ a => a)
    (fun _ a => pooled_sub a) m i here).mp (pooled_vacuous hq h r i here))

end Instruments
end Trays

#print axioms Trays.Instruments.conditions
#print axioms Trays.Instruments.recurs_iff
#print axioms Trays.Instruments.passage
#print axioms Trays.Instruments.modal_bound
#print axioms Trays.Instruments.varying
#print axioms Trays.Instruments.raw_of_all
#print axioms Trays.Instruments.pooled_empty
#print axioms Trays.Instruments.pooled_vacuous
#print axioms Trays.Instruments.pooled_sub
#print axioms Trays.Instruments.finite_meet
#print axioms Trays.Instruments.closing
#print axioms Trays.Instruments.no_meets
