import CompleteTable
/-! The delayed binary slots distinguish every input bit. An input bank can be recovered continuously on the compact panel. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]
variable {α β : Reel}

theorem read_probe (A : Bank) (k : ℕ) (w : 1 ≤ k) :
    screen (nextBit^[5*whenCheck k] (beginTape A)) 0 = probe (dark A) k 0 := by
  have h : p (0+1) ∣ whenCheck k :=
    dvd_trans (divides w) (Nat.dvd_mul_right (p k) (last k))
  rw [read_colour (x:=beginTape A) (α:=reel (dark A)) rfl h]
  have e := test_bit (dark A) (pos k)
  rw [Nat.add_zero,at_zero] at e
  rw [e]
  change ((0 : Hue) + probe _ _) 0 = _
  rw [zero_add]

theorem bank_injective : Injective beginTape := by
  intro A B e
  funext i a b
  obtain ⟨j,r⟩ := sampled 1 (dot 0)
  have l : sample j 0 = 1 := (sees _).mp r 0 (by decide)
  obtain ⟨k,h,d,p,q,g⟩ := later i a b j 1
  have u := read_probe A _ h
  rw [e,read_probe B _ h] at u
  simp only [probe,address,dark,d,p,q,g] at u
  cases x : A i a b <;> cases y : B i a b <;> simp [x,y,l] at u ⊢

theorem same_branch {C : ClosedInput} {o o' y : Baire} (a : IsClosed C) (b : (o,y) ∈ C)
    (r : Nodes.graph C o = Nodes.graph C o') : (o',y) ∈ C := by
  obtain ⟨s,_,d,e⟩ := select_branch b vault
  have z := d
  rw [r] at z
  obtain ⟨w,g,p⟩ := branch_of a z
  have u : w = y := by
    funext n
    obtain ⟨i,j,f⟩ := arbitrarily_far d (n+1)
    exact (p i j n f).symm.trans (e i j n f)
  rwa [← u]
end
end Lens

#print axioms Lens.read_probe
#print axioms Lens.bank_injective
#print axioms Lens.same_branch
