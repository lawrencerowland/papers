import OnePrivateMark
import TapeDays
/-! What a fixed schedule identifies. The same lower bound applies to any processing of a full colour report and the raw bit on that day. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {A B : Bank} {i j n k t m a b : ℕ} {p₀ q₀ : ℕ × ℕ × ℕ} {H U : Dates}
variable {Y : Type} {R : Bank → ℕ → Y}


def oneAtOnce (R : Bank → ℕ → Y) :=
  ∀ t, ∃ q, ∀ A B, answerAt A q = answerAt B q → R A t = R B t

def detectsAll (R : Bank → ℕ → Y) (H : Dates) :=
  ∀ A B, EqOn (R A) (R B) H → A = B

def route (R : Bank → ℕ → Y) (H : Dates) := ∀ q, (H ∩ reads R q).Nonempty

def exceptAt (p : Address) : Bank := fun i a b => decide ((i,a,b) ≠ p)

theorem excepts (p : Address) : exceptAt p ≠ allGraph := by
  rintro e
  have d := congrArg (fun A => answerAt A p) e
  simp [answerAt,allGraph,exceptAt] at d

theorem full_day : oneAtOnce (fun A t => observed t A) := by
  intro t
  by_cases u : ∃ k, window k t
  · obtain ⟨k,q⟩ := u
    refine ⟨(issue k,row k,column k),fun A B h => ?_⟩
    by_contra d
    obtain ⟨l,a,b⟩ := depends d
    obtain rfl := one_window q a
    exact b h
  · refine ⟨(0,0,0),fun A B _ => ?_⟩
    by_contra e
    obtain ⟨k,r,_⟩ := depends e
    exact u ⟨k,r⟩

theorem one_data (f : ℕ → Bool × Hue → Y) :
    oneAtOnce (fun A t => f t (observed t A)) := by
  intro t
  obtain ⟨p,e⟩ := full_day t
  exact ⟨p,fun A B w => congrArg (f t) (e A B w)⟩

theorem one_raw : oneAtOnce rawAt := one_data (fun _ => Prod.fst)

theorem spot_iff (a : oneAtOnce R) (p : Address) (t : ℕ) :
    t ∈ reads R p ↔ R allGraph t ≠ R (exceptAt p) t := by
  constructor
  · intro h e
    have d := (h _ _).mp e
    simp [answerAt,allGraph,exceptAt] at d
  intro d
  obtain ⟨q,l⟩ := a t
  have w : q = p := by
    by_contra h
    exact d (l _ _ (by simp [answerAt,allGraph,exceptAt,h]))
  subst q
  intro A B
  refine ⟨fun b => ?_,l A B⟩
  by_contra n
  have c : answerAt (exceptAt p) p = false := by simp [answerAt,exceptAt]
  have v : answerAt allGraph p = true := rfl
  exact d (by
    cases e : answerAt A p <;> cases f : answerAt B p
    · exact (n (e.trans f.symm)).elim
    · exact (l _ _ (v.trans f.symm)).trans (b.symm.trans (l _ _ (e.trans c.symm)))
    · exact (l _ _ (v.trans e.symm)).trans (b.trans (l _ _ (f.trans c.symm)))
    · exact (n (e.trans f.symm)).elim)

theorem one_position (a : oneAtOnce R) (u : t ∈ reads R p₀) (v : t ∈ reads R q₀) :
    p₀ = q₀ := by
  by_contra h
  apply (spot_iff a _ _).mp u
  exact (v _ _).mpr (by simp [answerAt,exceptAt,allGraph,Ne.symm h])

theorem route_decides (h : route R H) : detectsAll R H := by
  intro A B b
  funext i x y
  obtain ⟨t,g,l⟩ := h (i,x,y)
  exact (l A B).mp (b g)

theorem route_required (a : oneAtOnce R)
    (h : ∀ B, EqOn (R allGraph) (R B) H → B = allGraph) : route R H := by
  intro p
  by_contra e
  apply excepts p
  apply h
  intro t d
  exact by_contra fun w => e ⟨t,d,(spot_iff a p t).mpr w⟩

theorem route_iff (a : oneAtOnce R) : detectsAll R H ↔ route R H :=
  ⟨fun h => route_required a (fun _ e => (h _ _ e).symm),route_decides⟩

theorem one_mark_test :
    ∃ y ∈ torch, ∀ {Y : Type} (R : Bank → ℕ → Y), oneAtOnce R → ∀ H,
      (∀ A B, EqOn (R A) (R B) H →
        (Chorus.carries nextBit (beginTape A) {y} ↔ Chorus.carries nextBit (beginTape B) {y}))
        ↔ route R H := by
  obtain ⟨y,u,p⟩ := exact_mark
  refine ⟨y,u,fun R b H => ⟨fun e => route_required b (fun B l => (p B).mp
    ((e _ _ l).mp ((p _).mpr rfl))),fun h A B j => ?_⟩⟩
  rw [route_decides h _ _ j]
end
end Lens

#print axioms Lens.excepts
#print axioms Lens.full_day
#print axioms Lens.one_data
#print axioms Lens.one_raw
#print axioms Lens.spot_iff
#print axioms Lens.one_position
#print axioms Lens.route_decides
#print axioms Lens.route_required
#print axioms Lens.route_iff
#print axioms Lens.one_mark_test
