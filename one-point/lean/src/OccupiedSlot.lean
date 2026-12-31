import DistinctDials
/-! A high occupied data slot starts the stock word. It cannot copy even two suitably chosen positive joint visits to the lamp. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {q : P} {j₀ : P → Baire} {S : Set (P × Album)}
variable {C : ClosedInput} {o y₀ : Baire} {J : Set ℕ} {H : Album}
variable [Layout]
variable {K : Set Tape} {W : Dates} {D : Set Hue}
variable {c d e : Hue × Hue} {O : Set Tape}

theorem rejected_stock (K : Set Tape) (h : tapeWorks A K) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (∀ y ∈ K, nextBit^[5*a] y ∈ torch ∧ nextBit^[5*b] y ∈ torch) ∧
      ∀ f : Hue, ¬ ((reel stock a).2.1 + f (rank a) = 0 ∧
        (reel stock b).2.1 + f (rank b) = 0) := by
  have w := lamp_only (read_tape h)
  obtain ⟨k,_,i,p₁,j,p₂,v₁,v₂,r,_⟩ := occupied w 0 0
  have a : 0 < p k*1+i := by have := pos k;omega
  have b : 0 < p k*2+j := by have := pos k;omega
  refine ⟨_,_,a,b,fun y u =>
    ⟨(v₁.resolve_left a.ne').2.2 y u,(v₂.resolve_left b.ne').2.2 y u⟩,?_⟩
  intro f q
  have l := (w.2.2 _ v₁ a).1.2
  have z := (w.2.2 _ v₂ b).1.2
  rw [neutral _ p₁] at l
  rw [audit _ p₂,check_dark,Pi.zero_apply,plain] at z
  rw [neutral _ p₁,l,zero_add,r,audit _ p₂] at q
  have d := q.2
  rw [q.1,add_zero] at d
  simp only [turn,z,zero_add] at d
  simp [check,stock,lit,enough] at d

theorem slot_grid (u : Tag) (q : slot t) :
    ∃ f g, aligned (reel u) t (rank t) stock f g := by
  obtain ⟨v,f,g,h⟩ := grid u q.2
  have d : 1 ≤ last (rank t) := by have := beyond (rank t);omega
  refine ⟨0 + submask f (rank t) 1,0+g,fun i b => ?_⟩
  have w := within _ h d b
  have z : t - p (rank t) + p (rank t)*1 = t := by
    rw [mul_one,Nat.sub_add_cancel (Nat.le_of_dvd q.1 (rank_div t))]
  rw [z] at w
  simp only [child,one_ne_zero,if_false,if_true] at w
  exact w

theorem free_gate (h : tapeWorks A K) :
    ∃ (n : ℕ) (O : Set Tape), IsOpen O ∧ K ⊆ O ∧ O ⊆ torch ∧
      ∀ t, p n ∣ t → nextBit^[5*t] (beginTape A) ∈ O → ¬slot t := by
  obtain ⟨a,b,a₀,b₀,l,f⟩ := rejected_stock _ h
  let O := torch ∩ (nextBit^[5*a] ⁻¹' torch ∩ nextBit^[5*b] ⁻¹' torch)
  refine ⟨a+b,O,torch_clopen.2.inter ((torch_clopen.2.preimage (continuous_next.iterate _)).inter
    (torch_clopen.2.preimage (continuous_next.iterate _))),fun y z => ⟨h.1 z,l y z⟩,
    inter_subset_left _ _,fun t d v e => ?_⟩
  have g := rank_ge e.1 d
  obtain ⟨w,y,u⟩ := slot_grid (dark A) e
  have l₁ (i : ℕ) (p' : i < p (rank t))
      (s : nextBit^[5*i] (nextBit^[5*t] (beginTape A)) ∈ torch) :
      (reel stock i).2.1 + w (rank i) = 0 ∨ i = 0 := by
    rw [←iterate_add_apply,Nat.add_comm,← Nat.mul_add,lit_from,u _ p',framed,← early _ p'] at s
    by_cases z : i = 0
    · exact Or.inr z
    · left
      simpa only [turn,place,if_neg z] using s.2
  apply f w
  have m := grows (rank t)
  exact ⟨(l₁ a (by omega) v.2.1).resolve_right (by omega),
    (l₁ b (by omega) v.2.2).resolve_right (by omega)⟩
end
end Lens

#print axioms Lens.rejected_stock
#print axioms Lens.slot_grid
#print axioms Lens.free_gate
