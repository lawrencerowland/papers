import Hue
/-! Each clopen colour test factors through a finite group. Each instruction is addressed at arbitrarily high levels. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}

open PiNat

def resolved (n : ℕ) (V : Shade) := ∀ {x y}, take n x = take n y → x ∈ V → y ∈ V

theorem resolution (o : IsClopen V) : ∃ n, resolved n V := by
  have w (x : Hue) : ∃ n : ℕ, x ∈ V → cylinder x n ⊆ V := by
    by_cases u : x ∈ V
    · obtain ⟨D,⟨y,k,rfl⟩,e,b⟩ := (isTopologicalBasis_cylinders (fun _ => Digit)).mem_nhds_iff.mp
        (o.2.mem_nhds u)
      exact ⟨k,fun _ => by rw [mem_cylinder_iff_eq.mp e];exact b⟩
    · exact ⟨0,fun e => (u e).elim⟩
  choose f q using w
  let J := fun j : V => cylinder j.val (f j.val)
  obtain ⟨F,d⟩ := o.1.isCompact.elim_finite_subcover J (fun _ => isOpen_cylinder _ _ _)
    (fun x u => mem_iUnion.mpr ⟨⟨x,u⟩,self_mem_cylinder _ _⟩)
  let g : V → ℕ := fun x => f x.val
  refine ⟨F.sup g,?_⟩
  intro x y e h
  obtain ⟨j,p,l⟩ := mem_iUnion₂.mp (d h)
  have a : f j.val ≤ F.sup g := Finset.le_sup (f:=g) p
  apply q _ j.property
  rw [←mem_cylinder_iff_eq.mp (show x ∈ cylinder j.val (f j.val) from l)]
  exact (sees x).mp (lower a e.symm)

theorem approximates (n : ℕ) (b : y ∈ challenge i) :
    ∃ j, sample j ∈ challenge i ∧ take n (sample j) = take n y := by
  have r := ordinary b
  by_cases h : ask i = ∅
  · rw [challenge,if_pos h,if_neg r] at b
    obtain ⟨a,rfl⟩ := b
    have q : sample (Nat.pair 1 a.val) = dot a.val := by simp [sample]
    exact ⟨_,by rw [q,challenge,if_pos h,if_neg r];exact mem_range_self a,by rw [q]⟩
  · rw [challenge,if_neg h] at b
    obtain ⟨r,a⟩ := resolution (clopen i)
    obtain ⟨j,w⟩ := sampled (n+r) y
    have t := a (lower (Nat.le_add_left _ _) w.symm) b
    exact ⟨j,included _ t,lower (Nat.le_add_right _ _) w⟩

def issue (k : ℕ) := k.unpair.1
def row (k : ℕ) := k.unpair.2.unpair.1
def column (k : ℕ) := k.unpair.2.unpair.2.unpair.1
def paint (k : ℕ) := sample k.unpair.2.unpair.2.unpair.2.unpair.1
def address (A : Bank) (k : ℕ) := A (issue k) (row k) (column k)

theorem before (k : ℕ) : issue k ≤ k ∧ row k ≤ k ∧ column k ≤ k := by
  have p (n : ℕ) : n.unpair.1 ≤ n ∧ n.unpair.2 ≤ n := by
    have a := Nat.left_le_pair n.unpair.1 n.unpair.2
    have b := Nat.right_le_pair n.unpair.1 n.unpair.2
    simpa using And.intro a b
  exact ⟨(p _).1,(p _).1.trans (p _).2,((p _).1.trans (p _).2).trans (p _).2⟩

theorem later (i a b j m : ℕ) :
    ∃ k ≥ m, issue k = i ∧ row k = a ∧ column k = b ∧ paint k = sample j := by
  refine ⟨i.pair (a.pair (b.pair (j.pair m))),?_,by simp [issue,row,column,paint]⟩
  exact ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _)).trans
    ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _))

end
end Lens

#print axioms Lens.resolution
#print axioms Lens.approximates
#print axioms Lens.before
#print axioms Lens.later
