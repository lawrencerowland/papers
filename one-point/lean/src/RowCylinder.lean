import WideBlocks
/-! A single finite accuracy works uniformly over a compact set of labels. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {g h : Hue} {y z : RowLabel} {F G : RowLabel → RowLabel}
variable {s v w : Dressed} {A B : Dressed → Dressed} {d : ℕ}
variable {U V : Set RowWord} {D : Set Dressed} {u : RowWord}

theorem glimpse_lower (d : m ≤ n) (e : glimpse n s = glimpse n v) :
    glimpse m s = glimpse m v :=
  Prod.ext (glance_lower d (congrArg Prod.fst e)) (lower d (congrArg Prod.snd e))

theorem glimpse_inj (e : ∀ n, glimpse n s = glimpse n v) : s = v :=
  Prod.ext (glance_inj fun n => congrArg Prod.fst (e n))
    (Subtype.ext (funext fun i => (sees _).mp (congrArg Prod.snd (e (i+1))) i
      (Nat.lt_succ_self _)))

theorem glimpse_cont (n : ℕ) : Continuous (glimpse n) :=
  ((glance_cont n).comp continuous_fst).prod_mk
    ((take_cont n).comp (continuous_subtype_val.comp continuous_snd))

theorem finite_glance (c : IsCompact D) (o : IsOpen U) (g : sequenceOf '' D ⊆ U) :
    ∃ n, ∀ y z, z ∈ D → glimpse n y = glimpse n z →
      ∀ u : RowWord, (∀ i < n, u i = sequenceOf y i) → u ∈ U := by
  let P := Dressed × Dressed × RowWord
  let S (n : ℕ) : Set P := {v | v.2.1 ∈ D ∧ glimpse n v.1 = glimpse n v.2.1 ∧
    v.2.2 ∉ U ∧ ∀ i < n, v.2.2 i = sequenceOf v.1 i}
  have a : ∀ n, IsClosed (S n) := by
    intro n
    have u : IsClosed {v : P | ∀ i < n, v.2.2 i = sequenceOf v.1 i} := by
      simp only [setOf_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq
        ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
        ((continuous_apply i).comp (seq_cont.comp continuous_fst))
    exact (c.isClosed.preimage (continuous_fst.comp continuous_snd)).inter
      ((isClosed_eq ((glimpse_cont n).comp continuous_fst)
        ((glimpse_cont n).comp (continuous_fst.comp continuous_snd))).inter
        ((o.isClosed_compl.preimage (continuous_snd.comp continuous_snd)).inter u))
  have b : ∀ n, S (n+1) ⊆ S n := fun _ _ l =>
    ⟨l.1,glimpse_lower (Nat.le_succ _) l.2.1,l.2.2.1,fun i e => l.2.2.2 i (by omega)⟩
  by_contra! w
  have e : ∀ n, (S n).Nonempty := by
    intro n
    obtain ⟨y,z,v,h,u,t,k⟩ := w n
    exact ⟨(y,z,u),v,h,k,t⟩
  obtain ⟨v,h⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S b e (a 0).isCompact a
  have k := mem_iInter.mp h
  have l : v.1 = v.2.1 := glimpse_inj (fun n => (k n).2.1)
  have t : v.2.2 = sequenceOf v.1 := funext fun i => (k (i+1)).2.2.2 i (Nat.lt_succ_self _)
  exact (k 0).2.2.1 (g ⟨v.2.1,(k 0).1,by rw [t,l]⟩)
end
end Lens

#print axioms Lens.glimpse_lower
#print axioms Lens.glimpse_inj
#print axioms Lens.glimpse_cont
#print axioms Lens.finite_glance
