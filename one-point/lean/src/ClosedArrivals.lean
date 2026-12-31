import OrbitCopies
/-! One compact carrying set within the common phase works at every precision. Joint arrivals in the closure, restricted to the originally prescribed dates, still pass the return test. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}
variable [CompactSpace X] [T2Space X]
variable {A S B : Dates} {t m d : ℕ} {i j : ℕ × ℕ+}

theorem copy_carries (c : Continuous T) (x : X) (a : positive S) :
    Chorus.carries T x (copyCore T x S) := by
  refine ⟨isClosed_iInter fun _ => isClosed_closure, copy_nonempty T x a,?_⟩
  intro V o v
  obtain ⟨i,l⟩ := copy_near o v
  exact (retained_late a i).weaken fun t g =>
    ⟨g.1,l (subset_closure ⟨t,g.2,g.1,rfl⟩),fun _ e => l (copy_next c g.2 e)⟩

theorem copy_region (b : 0 ∈ S) (r : ∀ t ∈ S, 0 < t → T^[t] x ∈ U)
    (i : ℕ × ℕ+) : copyRange T x (copyOffsets S i) ⊆ closure U := by
  refine closure_mono ?_
  rintro _ ⟨t,a,v,rfl⟩
  exact r t (retained_member b a) v

theorem closed_arrivals (c : Continuous T) (h : A ∈ central)
    (r : ∀ t ∈ A, 0 < t → T^[t] x ∈ U) :
    ∃ K ⊆ commonPhase T x, K ⊆ closure U ∧ Chorus.carries T x K ∧
      ∀ V, IsOpen V → K ⊆ V → A ∩ Chorus.move T x K (V ∩ closure U) ∈ central := by
  obtain ⟨S,a,b,q⟩ := central_seed h
  have l := copy_region b (fun t g v => r t (q t g v) v)
  refine ⟨_,copy_phase T x S,(iInter_subset _ (0,1)).trans (l _),copy_carries c x a,?_⟩
  intro V o v
  obtain ⟨i,d⟩ := copy_near o v
  have e := subset_inter d (l i)
  refine retained_use a i fun t w p =>
    ⟨q _ (retained_member b w) p,p,e (subset_closure ⟨t,w,p,rfl⟩),?_⟩
  exact fun _ j => e (copy_next c w j)

def edgeTimes (T : X → X) (K U : Set X) : Dates :=
  {t | 0 < t ∧ MapsTo T^[t] K (closure U) ∧ ∃ y ∈ K, T^[t] y ∈ frontier U}

theorem edge_witness (c : Continuous T) (h : Diary T x U ∈ central)
    (e : ¬ compactEntry T x U) :
    ∃ K ⊆ commonPhase T x, K ⊆ closure U ∧ Chorus.carries T x K ∧
        Diary T x U ∩ edgeTimes T K U ∈ central := by
  obtain ⟨K,v,d,m,b⟩ := closed_arrivals c h (fun _ g _ => g.2)
  refine ⟨K,v,d,m,?_⟩
  have w : ¬ approaches T K U := fun a => e ⟨K,d,m,a⟩
  unfold approaches at w
  push_neg at w
  obtain ⟨V,o,j,q⟩ := w
  obtain ⟨S,s,u,l⟩ := central_seed (b _ o j)
  apply seed_central s u
  intro t r p
  obtain ⟨a,_,_,g⟩ := l t r p
  refine ⟨a,p,fun _ j => (g _ j).2,?_⟩
  by_contra! k
  apply q t
  intro y z
  refine ⟨(g y z).1,?_⟩
  by_contra f
  exact k y z ⟨(g y z).2,fun r => f (interior_subset r)⟩
end
end Lens

#print axioms Lens.copy_carries
#print axioms Lens.copy_region
#print axioms Lens.closed_arrivals
#print axioms Lens.edge_witness
