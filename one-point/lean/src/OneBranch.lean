import AllViews
/-! If a carrying set misses a colour then the display on that set contains an entire permitted palette. This includes limit colours even for infinitely many choices of palette. -/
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

theorem recover_data (a : IsClosed C) (r : depicts C j₀ S)
    (w : readable (deposit (Nodes.graph C (j₀ q))) W D) (d : IsClosed D) (u : D ≠ univ) :
    ∃ H, (q,H) ∈ S ∧ spanOf H ⊆ D := by
  let A := deposit (Nodes.graph C (j₀ q))
  obtain ⟨M,p⟩ := missing d u
  choose s z f G h b e using fun n => one_view a r w (p (n+M) (by omega))
  let g : ℕ → Attempt := fun n => (s n,z n,f n)
  have l : ∀ n, g n ∈ trials A W := h
  obtain ⟨v,c,φ,t,y⟩ := (closed_trials A W).isCompact.tendsto_subseq l
  change passes A W v.1 v.2.1 v.2.2 at c
  obtain ⟨i,m⟩ := keep_choosing (C:=∅) (lamp_only w) c
  obtain rfl := exceptional (i:=i) (G:=Nodes.graph C (j₀ q)) ⟨_,m.2⟩
  have j := m.2
  dsimp only [A] at j
  rw [deposited] at j
  obtain ⟨o,l',t'⟩ := branch_of a j
  obtain ⟨H,b',e'⟩ := r.1 _ _ l'
  refine ⟨H,b',closure_minimal ?_ d⟩
  rintro _ ⟨i,rfl⟩
  apply all_digits d
  intro n
  let k := n+i
  obtain ⟨a,b₁,b₂⟩ := arbitrarily_far j (k+1)
  obtain ⟨N,c₁,c₂⟩ := ((select_eventually y b₁).and (eventually_ge_atTop (k+1))).exists
  change a ∈ laterOn (s (φ N)) vault at c₁
  obtain ⟨p₁,p₂,p₃⟩ := (b (φ N)).2.2
  have p₄ := read_digits t' e' p₂ p₃ b₁ c₁ b₂ (show i ≤ k by dsimp only [k];omega)
  obtain ⟨x,x₁,x₂⟩ := e (φ N) i
  have z' := t.id_le N
  have x₃ := (lower (by omega : k+1 ≤ φ N+M) x₂).trans p₄.symm
  exact ⟨x,x₁,lower (by dsimp only [k];omega) x₃⟩

theorem recover (a : IsClosed C) (r : depicts C j₀ S)
    (w : works (deposit (Nodes.graph C (j₀ q))) K) (u : display '' K ≠ univ) :
    ∃ H, (q,H) ∈ S ∧ spanOf H ⊆ display '' K :=
  recover_data a r (recorded w) (w.2.1.isCompact.image display_cont).isClosed u

theorem permitted (a : IsClosed C) (r : depicts C j₀ S) :
    holds (deposit (Nodes.graph C (j₀ q))) D ↔
      D = univ ∨ ∃ H, (q,H) ∈ S ∧ spanOf H ⊆ D := by
  constructor
  · rintro ⟨K,w,h⟩
    by_cases b : display '' K = univ
    · exact Or.inl (Subset.antisymm (subset_univ _) (b ▸ h))
    · obtain ⟨H,e,u⟩ := recover a r w b
      exact Or.inr ⟨_,e,u.trans h⟩
  · rintro (rfl|⟨_,e,u⟩)
    · exact full_spectrum _
    · exact by_branch r e u
end
end Lens

#print axioms Lens.recover_data
#print axioms Lens.recover
#print axioms Lens.permitted
