import LensPressure
/-! At a maximal fit a proper request recovers the entire input bank. The selected question must be contained in the requested set. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]
variable {W : Dates} {R : ℕ → Set (Chips n)}
variable {C : Finset (Chips n)} {d : Chips n}

theorem return_from (o : resolved n V) (h : take n x ∈ take n '' V) : x ∈ V := by
  obtain ⟨y,b,e⟩ := h
  exact o e b

theorem agree_bank (h : supported A R W)
    (e : ∀ t ∈ W, compatible R (lit B s z) f C t)
    (m : largest R W C) (q : R 0 ≠ univ) : B = A := by
  funext i a b
  have p (j : ℕ) := forced h e m (digit_shift j i a b z s A B n)
  by_contra u
  apply q
  apply eq_univ_of_forall
  intro d
  let y := pad d
  rw [←show take n y = d from take_pad d]
  cases w : B i a b <;> cases v : A i a b
  · exact (u (w.trans v.symm)).elim
  · obtain ⟨j,d⟩ := sampled n (y-z)
    have l := p j
    simp only [lit,w,v,Bool.false_eq_true,if_false,if_true,map_sub,map_zero,d] at l
    have r : take n z - (0 - (take n y - take n z)) = take n y := by abel
    rwa [r] at l
  · obtain ⟨j,d⟩ := sampled n (z-y)
    have l := p j
    simp only [lit,w,v,Bool.false_eq_true,if_false,if_true,map_sub,map_zero,d] at l
    have r : take n z - (take n z - take n y - 0) = take n y := by abel
    rwa [r] at l
  · exact (u (w.trans v.symm)).elim

theorem requires_chart (h : supported A R W)
    (e : ∀ t ∈ W, compatible R (lit B s z) f C t)
    (m : largest R W C) (p' : pick s i) :
    take n '' challenge i ⊆ R 0 := by
  rintro _ ⟨y,b,rfl⟩
  obtain ⟨j,t,w⟩ := approximates n b
  have v := forced h e m (question_shift z p' t A B n)
  change take n z - take n (z - sample j) ∈ R 0 at v
  rw [map_sub,sub_sub_cancel,w] at v
  exact v

end
end Lens

#print axioms Lens.return_from
#print axioms Lens.agree_bank
#print axioms Lens.requires_chart
