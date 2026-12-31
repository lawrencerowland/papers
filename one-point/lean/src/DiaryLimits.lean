import AtMostOnce
/-! Removing arbitrary days that are not piecewise syndetic preserves the dates test. In particular one lost or altered day cannot affect it. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {P X : Type} [TopologicalSpace P] [TopologicalSpace X] {T : X → X} {x y z : X}
variable {K V U : Set X} {n m k t : ℕ}

theorem remove_sparse {S R : Dates} (s : S ∈ central) (h : ¬ PS R) :
    S \ R ∈ central := by
  obtain ⟨W,v,a,d⟩ := central_seed s
  let E := {t | t ∈ R ∧ 0 < t}
  have l : ¬PS E := fun p => h (p.up fun _ b => b.1)
  obtain ⟨w,u,m,b⟩ := ((positive_power v).delete l).keep 0
  obtain ⟨X,p,r,k,T,t,g,x,V,o,v,e⟩ := Orbit.positive u ((b _ le_rfl).mpr
    ⟨a,fun z => (Nat.lt_irrefl _) z.2⟩)
  refine ⟨X,p,r,k,T,t,g,x,V,o,v,fun i y z => ?_⟩
  have q := m _ (e _ y z).2
  exact ⟨d _ q.1 y,fun r => q.2 ⟨r,y⟩⟩

theorem insensitive {S R A : Dates} (d : ¬ PS A)
    (b : ∀ t, t ∉ A → (t ∈ S ↔ t ∈ R)) : S ∈ central ↔ R ∈ central := by
  have w {B C : Dates} (l : B ∈ central) (k : ∀ t, t ∉ A → t ∈ B → t ∈ C) : C ∈ central := by
    obtain ⟨V,p,v,q⟩ := central_seed (remove_sparse l d)
    exact seed_central p v (fun i u t => k i (q i u t).2 (q i u t).1)
  exact ⟨fun h => w h fun i a => (b i a).mp,fun h => w h fun i a => (b i a).mpr⟩

theorem few_not_ps {S : Dates} (h : S.Finite) : ¬PS S := by
  obtain ⟨N,b⟩ := h.bddAbove
  intro p
  obtain ⟨i,a,l⟩ := p.late (N+1)
  exact (Nat.not_succ_le_self _) (l.trans (b a))

theorem all_restricted_diaries [Layout] (x : Tape) {U : Set Tape} (h : U ⊆ torch) (A : Dates) :
    Diary nextBit x (withLamp U) ∩ A ∈ central ↔ Diary nextBit x torch ∩ A ∈ central := by
  apply insensitive (few_not_ps (one_date x).finite)
  exact fun t w => and_congr_left' (and_congr_right' (lamp_agrees h w))
end
end Lens

#print axioms Lens.remove_sparse
#print axioms Lens.insensitive
#print axioms Lens.few_not_ps
#print axioms Lens.all_restricted_diaries
