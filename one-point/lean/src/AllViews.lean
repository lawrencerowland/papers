import SingleView
/-! Passing the lamp tests is a closed condition with one common schedule. A subsequence therefore retains genuine infinite progress in the limit. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {q : P} {j₀ : P → Baire} {S : Set (P × Album)}
variable {C : ClosedInput} {o y₀ : Baire} {J : Set ℕ} {H : Album}
variable [Layout]
variable {K : Set State} {W : Dates} {D : Set Hue}

abbrev Attempt := Word × Hue × Hue

def trials (A : Bank) (W : Dates) := {v : Attempt | passes A W v.1 v.2.1 v.2.2}
theorem closed_trials (A : Bank) (W : Dates) : IsClosed (trials A W) := by
  let e : Attempt → Candidate 0 := fun v => (lit A v.1 v.2.1,v.2.2,0)
  have c : Continuous e := (continuous_const.prod_mk (continuous_const.prod_mk
    (continuous_fst.prod_mk continuous_snd.fst))).prod_mk (continuous_snd.snd.prod_mk continuous_const)
  have d : trials A W = ⋂ i ∈ W, e ⁻¹' agreeing (n:=0) (fun _ => univ) ∅ i := by
    ext v
    simp only [trials,passes,mem_setOf,mem_iInter,mem_preimage,agreeing,e,moves,Finset.image_empty]
  rw [d]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => (closed_choice _ _ _).preimage c

theorem all_digits (d : IsClosed D) (h : ∀ n, take n x ∈ take n '' D) : x ∈ D := by
  by_contra w
  obtain ⟨V,o,b,u⟩ := exclude d w
  obtain ⟨n,q⟩ := resolution o
  exact u (return_from q ((image_mono b) (h n)))

theorem missing (d : IsClosed D) (e : D ≠ univ) :
    ∃ m, ∀ n ≥ m, take n '' D ≠ univ := by
  by_contra! h
  apply e
  apply eq_univ_of_forall
  intro x
  apply all_digits d
  intro m
  obtain ⟨n,b,g⟩ := h m
  have v : take n x ∈ take n '' D := by rw [g];exact mem_univ _
  obtain ⟨y,a,p⟩ := v
  exact ⟨y,a,lower b p⟩

theorem same_box {G : Album} (e : number k H = number k G) (r : i ≤ k) :
    take (k+1) (H i) = take (k+1) (G i) := by
  have d : table k H = table k G := by rw [←returns_table k H,e,returns_table]
  exact congrFun d ⟨i,Nat.lt_succ_of_le r⟩

theorem read_digits {G : Album} {y : Baire} {s' : Word}
    (h : extendsAll (laterOn s vault) y₀) (b : packed y₀ H)
    (c : extendsAll (laterOn s' vault) y) (e : packed y G)
    (l : t ∈ laterOn s vault) (r : t ∈ laterOn s' vault)
    (p : k < (Nodes.node t).1) (a : i ≤ k) :
    take (k+1) (H i) = take (k+1) (G i) := by
  apply same_box _ a
  rw [←b k,←e k,←h _ l _ p,←c _ r _ p]

theorem select_eventually {u : ℕ → Attempt} {a : Attempt} (h : Tendsto u atTop (𝓝 a))
    (b : t ∈ laterOn a.1 vault) : ∀ᶠ i in atTop, t ∈ laterOn (u i).1 vault := by
  have f := (((continuous_apply t).comp (continuous_fst (X:=Word) (Y:=Hue × Hue))).tendsto a).comp h
  exact (f.eventually (isOpen_discrete ({true} : Set Bool) |>.mem_nhds b.2)).mono
    fun i e => ⟨b.1,e⟩
end
end Lens

#print axioms Lens.closed_trials
#print axioms Lens.all_digits
#print axioms Lens.missing
#print axioms Lens.same_box
#print axioms Lens.read_digits
#print axioms Lens.select_eventually
