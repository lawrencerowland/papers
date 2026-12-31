import ThroughLamp
/-! The answer sets of any continuous experiment on a Polish input space are analytic columns. The target and the lamp are clopen. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]
variable {W : Dates} {R : Set (Chips n)}
variable {C : Finset (Chips n)} {d : Chips n}

open MeasureTheory

def obeys {P : Type} (E : Shade → Set P) :=
  (∀ x, x ∈ E univ) ∧ (∀ x, x ∉ E ∅) ∧
  ∀ U V, IsClopen U → IsClopen V → U ⊆ V → E U ⊆ E V

def columns {P : Type} [TopologicalSpace P] (E : Shade → Set P) :=
  ∀ V, IsClopen V → AnalyticSet (E V)

variable {P : Type} [TopologicalSpace P] {E : Shade → Set P}

theorem pull {Z : Type} [TopologicalSpace Z] [T2Space Z] [PolishSpace P]
    {S : Set Z} {f : P → Z} (c : Continuous f) (h : AnalyticSet S) : AnalyticSet (f ⁻¹' S) := by
  rw [AnalyticSet] at h
  rcases h with rfl|⟨g,r,rfl⟩
  · simpa using (analyticSet_empty (α:=P))
  · let H := {z : P × Baire | f z.1 = g z.2}
    have b : IsClosed H := isClosed_eq (c.comp continuous_fst) (r.comp continuous_snd)
    have t : f ⁻¹' range g = Prod.fst '' H := by
      ext x
      constructor
      · rintro ⟨y,l⟩
        exact ⟨(x,y),l.symm,rfl⟩
      · rintro ⟨⟨y,a⟩,e,rfl⟩
        exact ⟨a,Eq.symm e⟩
    rw [t]
    exact b.analyticSet.image_of_continuous continuous_fst

theorem chooseBit {Z : Type} [TopologicalSpace Z] {S : Set Z} (h : IsClopen S) :
    Continuous (fun x => decide (x ∈ S)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (tendsto_congr' _).mpr tendsto_const_nhds
  by_cases r : x ∈ S
  · exact eventually_of_mem (h.2.mem_nhds r) fun y v => by simp [v,r]
  · exact eventually_of_mem (h.1.isOpen_compl.mem_nhds r) fun y v => by
      simp [show y ∉ S from v,r]

theorem observable {Z : Type} [TopologicalSpace Z] {T : Z → Z} {S : Set Z}
    [PolishSpace P] (h : IsClopen S) (q : Continuous T) {f : P → Z} (c : Continuous f) :
    AnalyticSet {x | Diary T (f x) S ∈ central} := by
  let b := fun x i => decide (T^[i] (f x) ∈ S)
  have w : Continuous b := continuous_pi fun i => (chooseBit h).comp ((q.iterate i).comp c)
  have l : {x | Diary T (f x) S ∈ central} = b ⁻¹' DC := by
    ext x
    have y : days (b x) = Diary T (f x) S := by ext t;simp [days,b,Diary]
    exact (show Diary T (f x) S ∈ central ↔ days (b x) ∈ central by rw [y])
  rw [l]
  exact pull w upper

theorem test_analytic [PolishSpace P] (o : IsClopen V) {f : P → State} (c : Continuous f) :
    AnalyticSet {x | Diary step (f x) (filterBy V) ∈ central} :=
  observable (lamp_clopen.inter (o.preimage display_cont)) step_cont c

end
end Lens

#print axioms Lens.pull
#print axioms Lens.chooseBit
#print axioms Lens.observable
#print axioms Lens.test_analytic
