import EveryView
import MetricProximity
/-! Individual tolerances of arbitrary sizes turn the limit condition into a test on dates, with finitely many marks for each assignment. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [MetricSpace X] [CompactSpace X] {T f g : X → X} {x y z : X} {K U : Set X}

def individualRadii (T : X → X) (x : X) (K : Set X) :=
  ∀ ε : K → ℝ, (∀ y, 0 < ε y) → ∃ F : Finset K,
    Often (fun t => 0 < t ∧ ∃ y ∈ F, dist (T^[t] x) (T^[t] y.val) < ε y)

theorem finite_chase (c : Continuous T) (h : escorts T x K) : individualRadii T x K := by
  intro ε l
  let V := fun i : K × ℕ => {f : X → X |
    dist (T^[i.2] (f x)) (T^[i.2] (f i.1.val)) < ε i.1}
  have o : ∀ i, IsOpen (V i) := fun i =>
    isOpen_lt (((c.iterate i.2).comp (continuous_apply _)).dist
      ((c.iterate i.2).comp (continuous_apply _))) continuous_const
  have s : envelope T ⊆ ⋃ i, V i := by
    intro f u
    obtain ⟨y,b,a⟩ := h _ u
    obtain ⟨t,g⟩ := meet_dist.mp a _ (l ⟨y,b⟩)
    exact mem_iUnion.mpr ⟨(⟨y,b⟩,t),g⟩
  obtain ⟨F,u⟩ := (envelope_compact T).elim_finite_subcover V o s
  refine ⟨F.image Prod.fst,F.sup Prod.snd+1,fun n => ?_⟩
  obtain ⟨i,b,t⟩ := mem_iUnion₂.mp (u (time_in _ (n+1)))
  have w : i.2 ≤ F.sup Prod.snd := Finset.le_sup b
  exact ⟨i.2+(n+1),by omega,by omega,by omega,i.1,Finset.mem_image_of_mem _ b,
    by rw [iterate_add];exact t⟩

theorem assigned_test (c : Continuous T) : individualRadii T x K ↔ escorts T x K := by
  refine ⟨?_,finite_chase c⟩
  intro h f u
  by_contra! a
  have g (y : K) : ∃ e : ℝ, 0 < e ∧
      ∀ n : ℕ, e ≤ dist (T^[n] (f x)) (T^[n] (f y.val)) := by
    have d := a _ y.property
    rw [meet_dist] at d
    push_neg at d
    exact d
  choose δ b l using g
  obtain ⟨F,m,v⟩ := h (fun y => δ y/2) (fun y => half_pos (b y))
  let D (i : ℕ) (y : K) := {q : X → X |
    dist (T^[i] (q x)) (T^[i] (q y.val)) ≤ δ y/2}
  have d : IsClosed (⋃ i ∈ Finset.range (m+1), ⋃ y ∈ F, D i y) :=
    isClosed_biUnion_finset fun i _ => isClosed_biUnion_finset fun _ _ =>
      isClosed_le (((c.iterate i).comp (continuous_apply _)).dist
        ((c.iterate i).comp (continuous_apply _))) continuous_const
  have j : envelope T ⊆ ⋃ i ∈ Finset.range (m+1), ⋃ y ∈ F, D i y := by
    apply closure_minimal _ d
    rintro _ ⟨n,rfl⟩
    obtain ⟨t,w,k,_,y,y',z⟩ := v n
    refine mem_iUnion₂.mpr ⟨t-n,Finset.mem_range.mpr (by omega),mem_iUnion₂.mpr ⟨y,y',?_⟩⟩
    simp only [D,mem_setOf_eq,←iterate_add_apply,Nat.sub_add_cancel w]
    exact z.le
  obtain ⟨i,_,r⟩ := mem_iUnion₂.mp (j u)
  obtain ⟨y,_,w⟩ := mem_iUnion₂.mp r
  exact (half_lt_self (b y)).not_le ((l y i).trans w)
end
end Lens

#print axioms Lens.finite_chase
#print axioms Lens.assigned_test
