import Sightings

/-! Positive observations survive the deletion of a non-piecewise-syndetic
set of dates. A finite initial pattern of positive observations is permitted. -/
namespace Joint
noncomputable section
open Set Classical Blue Function

def matchAt (S : Dates) (L t : ℕ) := ∀ i < L, i ∈ S → t+i ∈ S

def AlignedReturns (S : Dates) :=
  ∀ d : ℕ, 0 < d → ∀ L, Often (fun t => d ∣ t ∧ matchAt S L t)

theorem long_gaps {B : Dates} (b : ¬PS B) (k : ℕ) :
    Often (fun t => ∀ i ≤ k, t+i ∉ B) := by
  have e : ¬Frequent B k := fun p => b ⟨k,p⟩
  unfold Frequent Run at e
  push_neg at e
  obtain ⟨m,L,p⟩ := e
  refine ⟨m+L,fun a => ?_⟩
  obtain ⟨j,g,v,w⟩ := p (a+m) (by omega)
  exact ⟨j,by omega,by omega,fun i l t => (w _ t (Nat.le_add_right j i)).not_le
    (Nat.add_le_add_left l j)⟩

theorem AlignedReturns.delete {S B : Dates} (h : AlignedReturns S) (b : ¬PS B) :
    AlignedReturns (S \ B) := by
  intro d hd L
  obtain ⟨e,g⟩ := h d hd L
  obtain ⟨k,s⟩ := long_gaps b (e+L)
  refine ⟨k+e,fun a => ?_⟩
  obtain ⟨r,l,u,v⟩ := s a
  obtain ⟨t,w,q,c,y⟩ := g r
  refine ⟨t,by omega,by omega,c,fun i o z => ⟨y i o z.1,?_⟩⟩
  have f := v (t+i-r) (by omega)
  rwa [Nat.add_sub_of_le (by omega : r ≤ t+i)] at f

def lights {X : Type*} (T : X → X) (x : X) (U : Set X) : Dates :=
  {n | T^[n] x ∈ U}

theorem from_system {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {T : X → X} (c : Continuous T) (h : Minimal T) (x : X) {U : Set X} (o : IsOpen U) :
    AlignedReturns (lights T x U) := by
  intro d hd L
  let I := (Finset.range L).filter (fun i => i ∈ lights T x U)
  let V := ⋂ i ∈ I, T^[i] ⁻¹' U
  have s : IsOpen V := isOpen_biInter_finset (fun _ _ => o.preimage (c.iterate _))
  have v : x ∈ V := mem_iInter₂.mpr fun _ e => (Finset.mem_filter.mp e).2
  apply (in_power h c s v d hd).weaken
  rintro t ⟨_,r,g⟩
  refine ⟨r,fun i a b => ?_⟩
  have l : T^[i] (T^[t] x) ∈ U :=
    mem_iInter₂.mp g i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr a,b⟩)
  change T^[t+i] x ∈ U
  rwa [Nat.add_comm,iterate_add_apply]

structure Plan (S : Dates) where
  p : ℕ → ℕ
  pos : ∀ i, 0 < p i
  strict : StrictMono p
  divides : ∀ i, p i ∣ p (i+1)
  copy : ∀ k a : ℕ, ∃ r, a ≤ r ∧ r+p k ≤ a+p (k+1) ∧ p k ∣ r ∧ matchAt S (p k) r

theorem plan {S : Dates} (z : AlignedReturns S) (N : ℕ) : ∃ D : Plan S, N < D.p 0 := by
  have g (d : ℕ) : ∃ m, d < m ∧ (0 < d → d ∣ m) ∧ ∀ a,
      ∃ r, a ≤ r ∧ r+d ≤ a+m ∧ d ∣ r ∧ matchAt S d r ∨ d = 0 := by
    by_cases h : 0 < d
    · obtain ⟨k,v⟩ := z d h d
      have e : k+1 ≤ d*(k+1) := Nat.le_mul_of_pos_left _ h
      refine ⟨d*(k+1)+d,by omega,fun _ => dvd_add (Nat.dvd_mul_right _ _) dvd_rfl,fun a => ?_⟩
      obtain ⟨r,l,b,t⟩ := v a
      exact ⟨r,Or.inl ⟨l,by omega,t⟩⟩
    · have u : d = 0 := by omega
      subst d
      simp
      exact ⟨1,Nat.zero_lt_one⟩
  choose m e l v using g
  let p := Nat.rec (motive:=fun _ => ℕ) (N+1) (fun _ t => m t)
  have h : StrictMono p := strictMono_nat_of_lt_succ fun i => e (p i)
  have q (i) : N < p i := (show N < p 0 from Nat.lt_succ_self _).trans_le (h.monotone (Nat.zero_le _))
  refine ⟨⟨p,fun k => lt_of_le_of_lt (Nat.zero_le _) (q k),h,fun k => l _ (lt_of_le_of_lt (Nat.zero_le _) (q k)),?_⟩,q 0⟩
  intro k a
  obtain ⟨r,t⟩ := v (p k) a
  exact ⟨r,t.resolve_right (by have := q k;omega)⟩

end
end Joint

#print axioms Joint.long_gaps
#print axioms Joint.AlignedReturns.delete
#print axioms Joint.from_system
#print axioms Joint.plan
