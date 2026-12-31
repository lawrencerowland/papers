import CountableHoles
/-! In an infinite minimal machine the equal-closure condition is automatic for changes on a countable set. The family of minimal entering plans is unchanged. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open Metric
variable {X : Type} [MetricSpace X] [CompactSpace X] {T : X → X}
variable {x a : X} {U V K : Set X} {n : ℕ} {J L : NonemptyCompacts X}

theorem no_lone_point [Infinite X] (m : Minimal T) (x : X) : Dense {x}ᶜ := by
  apply dense_iff_inter_open.mpr
  rintro P o ⟨a,l⟩
  by_contra b
  have w : ∀ z ∈ P, z = x := fun z u => by_contra fun f => b ⟨z,u,f⟩
  obtain ⟨n,k,q⟩ := m x P o ⟨a,l⟩
  let F := range fun i : Fin n => T^[i.val] x
  have f : F.Finite := finite_range _
  have s : MapsTo T F F := by
    rintro _ ⟨i,rfl⟩
    change T (T^[i.val] x) ∈ F
    rw [←iterate_succ_apply' T i.val x]
    rcases eq_or_lt_of_le (show i.val.succ ≤ n from i.isLt) with p|p
    · refine ⟨⟨0,k⟩,?_⟩
      change x = _
      rw [p]
      exact (w _ q).symm
    exact ⟨⟨i.val+1,p⟩,rfl⟩
  apply infinite_univ (α:=X)
  apply f.subset
  intro y _
  by_contra u
  obtain ⟨t,_,r⟩ := m x _ f.isClosed.isOpen_compl ⟨y,u⟩
  exact r (s.iterate t (show x ∈ F from ⟨⟨0,k⟩,rfl⟩))

theorem closure_after_list [Infinite X] (m : Minimal T) (o : IsOpen U)
    (q : (U \ V).Countable) : closure U ⊆ closure V := by
  letI := q.to_subtype
  let P := fun a : ↥(U \ V) => ({a.val} : Set X)ᶜ
  have s : ∀ a, IsOpen (P a) := fun _ => isClosed_singleton.isOpen_compl
  have d := dense_iInter_of_isOpen s (fun a => no_lone_point m _)
  apply closure_minimal _ isClosed_closure
  intro y u
  apply _root_.mem_closure_iff.mpr
  intro W w l
  obtain ⟨a,j,i,k⟩ := d.exists_mem_open (w.inter o) ⟨y,l,u⟩
  exact ⟨a,i,by_contra fun f => mem_iInter.mp j ⟨a,k,f⟩ rfl⟩

theorem retain_minimal (c : Continuous T) (m : Minimal T) (o : IsOpen U) (a : IsOpen V)
    (w : closure U = closure V) (q : (U \ V).Countable) (v : (V \ U).Countable)
    (h : leastEntry T x K U) : leastEntry T x K V := by
  refine ⟨h.1,keep_entry c m o a w.subset q h,?_⟩
  intro J s b f
  obtain ⟨L,i,g⟩ := pare_entry b f
  have e := h.2.2 L (i.trans s) g.1 (keep_entry c m a o w.symm.subset v g)
  exact Subset.antisymm s (e.symm.subset.trans i)

theorem same_minimal [Infinite X] (c : Continuous T) (m : Minimal T)
    (o : IsOpen U) (a : IsOpen V) (q : (U \ V).Countable) (v : (V \ U).Countable) :
    leastEntry T x K U ↔ leastEntry T x K V := by
  have w := Subset.antisymm (closure_after_list m o q) (closure_after_list m a v)
  exact ⟨retain_minimal c m o a w q v,retain_minimal c m a o w.symm v q⟩

theorem same_compact [Infinite X] (c : Continuous T) (m : Minimal T)
    (o : IsOpen U) (a : IsOpen V) (q : (U \ V).Countable) (v : (V \ U).Countable) :
    compactEntry T x U ↔ compactEntry T x V :=
  ⟨transfer_entry c m o a (closure_after_list m o q) q,
    transfer_entry c m a o (closure_after_list m a v) v⟩
end
end Lens

#print axioms Lens.no_lone_point
#print axioms Lens.closure_after_list
#print axioms Lens.retain_minimal
#print axioms Lens.same_minimal
#print axioms Lens.same_compact
