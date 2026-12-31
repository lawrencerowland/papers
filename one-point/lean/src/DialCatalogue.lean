import MovingDial
/-! Each setting has the same four comparison columns. The permitted extra lists depend analytically on the input and the value of the dial. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {S : Set (P × Album)} {j : P → Baire}
variable {q : P} {H : Album} {n m k i : ℕ} {D E : Shade}
variable [Layout] {x : Tape} {u : P → Tape}
variable {a : Profile P}
variable {R : Set (P × Hue)} {z y : Hue} {r : ℕ → ℕ}

def atDial (a : Profile P) (R : Set (P × Hue)) (z : Hue) : Profile P :=
  {a with dates := {q | (q,z) ∈ R}}

def dialLaw (a : Profile P) (R : Set (P × Hue)) :=
  AnalyticSet R ∧ ∀ z, coherent (atDial a R z)

def dialCatalogue (a : Profile P) (R : Set (P × Hue)) :=
  catalogue {a with dates := ∅} ∪ (fun p : P × Hue => (p.1,dialList p.2)) '' R

theorem dial_analytic [PolishSpace P] (b : dialLaw a R) : AnalyticSet (dialCatalogue a R) := by
  have h := b.2 0
  refine analytic_union ?_ (b.1.image_of_continuous
    (continuous_fst.prod_mk (dial_list_cont.comp continuous_snd)))
  exact analytic_union (list_analytic isClosed_univ.analyticSet _)
    (analytic_union (list_analytic h.insideAnalytic _)
      (analytic_union (list_analytic isClosed_empty.analyticSet _)
        (analytic_union (list_analytic h.closedAnalytic _)
          (analytic_union (prices_analytic h.costAnalytic _) (prices_analytic h.edgeAnalytic _)))))

theorem dial_total (a : Profile P) (R : Set (P × Hue)) (q : P) :
    ∃ H, (q,H) ∈ dialCatalogue a R :=
  ⟨spareList,Or.inl (Or.inl ⟨mem_univ _,rfl⟩)⟩

theorem lookup_dial :
    (q,H) ∈ dialCatalogue a R ↔ H = spareList ∨ q ∈ a.inside ∧ H = innerList ∨
      q ∈ a.closed ∧ H = mixedList ∨ (∃ n, q ∈ a.cost n ∧ H = shortList innerList n) ∨
      (∃ n, q ∈ a.edgeCost n ∧ H = shortList mixedList n) ∨ ∃ z, (q,z) ∈ R ∧ H = dialList z := by
  have e : (q,H) ∈ (fun p : P × Hue => (p.1,dialList p.2)) '' R ↔
      ∃ z, (q,z) ∈ R ∧ H = dialList z := by
    constructor
    · rintro ⟨⟨p,z⟩,b,t⟩
      change (p,dialList z) = (q,H) at t
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj t
      exact ⟨_,b,rfl⟩
    · rintro ⟨z,b,rfl⟩;exact ⟨(q,z),b,rfl⟩
  rw [dialCatalogue,mem_union,e,lookup_list]
  simp only [mem_empty_iff_false,false_and,false_or,or_assoc]

theorem programme_dial (v : Continuous j) (w : Injective j) (a : AnalyticSet S)
    (l : ∀ q, ∃ H, (q,H) ∈ S) :
    ∃ u, Continuous u ∧ Injective u ∧ indexedMenu S u ∧ ∀ q, dialReady (u q) := by
  obtain ⟨C,d,b,p⟩ := exclusive v w a
  refine ⟨_,begin_cont.comp (deposit_cont.comp ((continuous_graph C).comp v)),?_,⟨
    complete_start d b,fun _ _ => (allowed_iff _ _).symm.trans (permitted_tape d b),
    fun _ _ => tape_section b⟩,dial_ready d b⟩
  intro q x h
  obtain ⟨H,y⟩ := l q
  obtain ⟨o,e,_⟩ := b.2 _ _ y
  have u := congrFun (bank_injective h) vault
  simp only [comp_apply,deposited] at u
  exact w (p _ _ _ e (same_branch d e u))


end
end Lens

#print axioms Lens.dial_analytic
#print axioms Lens.dial_total
#print axioms Lens.lookup_dial
#print axioms Lens.programme_dial
