import Shorten

/- A countable union of compact families gives no more power
   here than one compact family. Finite cuts preserve bounded
   gaps, and make the pieces converge uniformly to the target. -/
open Set Function
namespace ThickTimes

variable {n m k l b t i j r s u v p q a d : ℕ}
variable {X Y Z : Word} {c : Bool}
variable {A S B H J : Set ℕ}
open TopologicalSpace Topology
namespace Regular
variable {C : Set Word} {F : ℕ → Set Word}
open scoped Classical

def joined (A : Set ℕ) (F : ℕ → Set Word) :=
  insert (base A) (⋃ n, trim A n '' F n)

theorem same_head (z : Word) (h : k ≤ n) : trim A n z ∈ PiNat.cylinder (base A) k := by
  intro i u
  by_cases a : i ∈ A <;> simp [trim,base,a,u.trans_le h]

theorem separates (h : X ≠ Y) : ∃ i, X i ≠ Y i := by
  by_contra! d
  exact h (funext d)

theorem joined_closed (p : ∀ n, IsCompact (F n)) (A : Set ℕ) : IsClosed (joined A F) := by
  apply isClosed_iff_nhds.mpr
  intro x h
  by_cases u : x = base A
  · exact Or.inl u
  obtain ⟨i,v⟩ := separates u
  let D := ⋃ n ∈ Finset.range (i+1), trim A n '' F n
  have c : IsCompact D :=
    (Finset.range (i+1)).isCompact_biUnion (fun n _ => (p n).image (trim_cont A n))
  by_cases y : x ∈ D
  · obtain ⟨n,_,e⟩ := mem_iUnion₂.mp y
    exact Or.inr (mem_iUnion.mpr ⟨n,e⟩)
  have o := (PiNat.isOpen_cylinder (fun _ => Bool) x (i+1)).mem_nhds
    (PiNat.self_mem_cylinder _ _)
  obtain ⟨z,⟨l,w⟩,e⟩ := h (PiNat.cylinder x (i+1) ∩ Dᶜ)
    (Filter.inter_mem o (c.isClosed.isOpen_compl.mem_nhds y))
  have b : z i = x i := l i (by omega)
  rcases e with t|t
  · exact (v (b.symm.trans (congrFun t i))).elim
  obtain ⟨n,g⟩ := mem_iUnion.mp t
  by_cases f : n < i+1
  · exact (w (mem_iUnion₂.mpr ⟨n,Finset.mem_range.mpr f,g⟩)).elim
  obtain ⟨q,_,rfl⟩ := g
  exact (v (b.symm.trans (same_head (A:=A) q (k:=i+1) (by omega : i+1 ≤ n) i (by omega)))).elim

theorem join_good (h : sigmaAllowed A) : ∃ C, normalized A C := by
  obtain ⟨F,p,r,w⟩ := h
  refine ⟨joined A F,(joined_closed p A).isCompact,?_,?_⟩
  · intro S a
    obtain ⟨_,⟨X,b,rfl⟩,t⟩ := r S a
    obtain ⟨n,g⟩ := mem_iUnion.mp b
    have e : trim A n X ∈ joined A F :=
      Or.inr (mem_iUnion.mpr ⟨n,mem_image_of_mem _ g⟩)
    exact ⟨_,mem_image_of_mem _ e,kept n t⟩
  intro z a
  rcases a with a|a
  · rw [a]
    exact base_good _
  obtain ⟨n,X,b,rfl⟩ := mem_iUnion.mp a
  obtain ⟨H,v,p⟩ := w _ (mem_image_of_mem _ (mem_iUnion.mpr ⟨n,b⟩))
  exact better X n v p

end Regular
end ThickTimes

#print axioms ThickTimes.Regular.same_head
#print axioms ThickTimes.Regular.separates
#print axioms ThickTimes.Regular.joined_closed
#print axioms ThickTimes.Regular.join_good
