import Branches

/-!
A diagonal projection with no closed projection for its complement.
Codes record the finite pairs of prefixes seen in a closed set.
-/
namespace Blue.Nodes
noncomputable section
open Set Function Classical Topology

def serial (x y : Baire) (n : ℕ) := Encodable.encode (cut x n,cut y n)

def description (C : ClosedInput) : Baire :=
  fun j => if (∃ u v n, (u,v) ∈ C ∧ serial u v n = j) then 0 else 1

def body (p : Baire) : ClosedInput := {z | ∀ n, p (serial z.1 z.2 n) = 0}

theorem same_cut {x y : Baire} {n : ℕ} (p : Agree n x y) : cut x n = cut y n := by
  have v : (fun i : Fin n => x i.val) = (fun i => y i.val) := funext fun i => p _ i.isLt
  unfold cut
  rw [v]

theorem decode_closed {C : ClosedInput} (h : IsClosed C) : body (description C) = C := by
  ext ⟨x,y⟩
  constructor
  · intro p
    apply (closed_test h x y).mpr
    intro n
    have a : description C (serial x y n) = 0 := p n
    dsimp only [description] at a
    split at a
    · rename_i e
      obtain ⟨u,v,k,b,t⟩ := e
      obtain ⟨x',y'⟩ := Prod.mk.inj (Encodable.encode_injective t :
        (cut u k,cut v k) = (cut x n,cut y n))
      have eq : k = n := congrArg Sigma.fst x'
      subst k
      refine ⟨u,v,b,?_,?_⟩
      · intro i l
        rw [←cut_read u l, x',cut_read x l]
      · intro i l
        rw [←cut_read v l, y',cut_read y l]
    · contradiction
  · intro p n
    exact if_pos ⟨x,y,n,p,rfl⟩

def universalDiagonal : ClosedInput := {z | z ∈ body z.1}
def diagonal := project universalDiagonal

theorem closed_diagonal : IsClosed universalDiagonal := by
  apply isClosed_iff_nhds.mpr
  rintro ⟨p,y⟩ q n
  let i := serial p y n
  let a := n+i+1
  have e := (PiNat.isOpen_cylinder (fun _ => ℕ) p a).mem_nhds (PiNat.self_mem_cylinder _ _)
  have f := (PiNat.isOpen_cylinder (fun _ => ℕ) y n).mem_nhds (PiNat.self_mem_cylinder _ _)
  obtain ⟨⟨u,v⟩,⟨x,z⟩,w⟩ := q _ (prod_mem_nhds e f)
  have u' : Agree a u p := x
  have v' : Agree n v y := z
  have l : Agree n u p := fun j h => u' j (by dsimp only [a]; omega)
  have t : serial u v n = i := by
    unfold serial
    rw [same_cut l,same_cut v']
    rfl
  have r : u (serial u v n) = 0 := w n
  rw [t,u' i (by dsimp only [a]; omega)] at r
  exact r

theorem no_complement : ¬ ∃ C : ClosedInput, IsClosed C ∧ project C = diagonalᶜ := by
  rintro ⟨C,h,q⟩
  let p := description C
  have a : p ∈ diagonal ↔ p ∈ project (body p) := Iff.rfl
  have b : body p = C := decode_closed h
  rw [b,q,mem_compl_iff] at a
  exact not_iff_self a.symm

end
end Blue.Nodes

#print axioms Blue.Nodes.same_cut
#print axioms Blue.Nodes.decode_closed
#print axioms Blue.Nodes.closed_diagonal
#print axioms Blue.Nodes.no_complement
