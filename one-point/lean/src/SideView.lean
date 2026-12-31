import RecurrentSide
/-! A repeatedly available side supplies the value at zero of a readable schedule at every precision. The same side and the same dates are used at all precisions. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {k l i j t n m a : ℕ} {x y z : Tape} {K U V : Set Tape} {A B : Bank}
variable {r : ℕ → ℕ} {I J : Dates}
variable {D E : Shade}
variable {W : Dates} {F : ℕ → Shade}

def initialReading (F : ℕ → Shade) (D : Shade) (n t : ℕ) :=
  if t = 0 then take n '' D else if p n ∣ t then take n '' F t else univ

theorem repeat_reading (a : positive W) (v : stableAway F)
    (b : cofinalCopies W (fun t => F t = D)) (n : ℕ) :
    reproduce (initialReading F D n) W := by
  intro d h L
  obtain ⟨e,j,q⟩ := v L
  have l := Nat.mul_pos h (Nat.mul_pos j (pos n))
  apply (often_side a v b l L).weaken
  rintro t ⟨p',r,m,w⟩
  have y := dvd_trans (Nat.dvd_mul_left _ _) r
  have u := dvd_trans (Nat.dvd_mul_right _ _) y
  have z := dvd_trans (Nat.dvd_mul_left _ _) y
  refine ⟨dvd_trans (Nat.dvd_mul_right _ _) r,fun i g f => ⟨m _ g f,?_⟩⟩
  by_cases k : i = 0
  · subst i
    simp only [Nat.add_zero,initialReading,if_neg p'.ne',if_pos z,w,if_true]
    exact Subset.rfl
  have a := Nat.pos_of_ne_zero k
  have c := Nat.add_pos_left p' i
  simp only [initialReading,if_neg c.ne',if_neg k,Nat.dvd_add_right z,q _ u i a g.le]
  exact Subset.rfl

theorem side_readable (a : positive W) (z : 0 ∈ W) (v : stableAway F)
    (b : cofinalCopies W (fun t => F t = D))
    (s : ∀ i ∈ W, 0 < i → nextBit^[5*i] (beginTape A) ∈ screened (F i)) :
    readable A W D := by
  intro n
  refine ⟨_,⟨z,repeat_reading a v b n,fun t w p' => ?_⟩,by simp [initialReading]⟩
  have y := s t w p'
  refine ⟨(lit_from _ _).mp y.1,?_⟩
  rw [initialReading,if_neg p'.ne']
  by_cases q : p n ∣ t
  · rw [if_pos q,← grid_colour A q]
    exact mem_image_of_mem _ y.2
  · rw [if_neg q]
    exact mem_univ _

theorem frame_chain (v : StrictMono r) : chainLaw (p ∘ r) :=
  subchain ⟨grows,fun _ _ l => divides l⟩ v

theorem band_lamp (v : alternating r I) (y : x ∈ alignedStarts)
    (l : 0 < i) (u : nextBit^[5*i] x ∈ switchLamp r I D E) :
    nextBit^[5*i] x ∈ screened (bandColour (p ∘ r) I D E i) := by
  have a : nextBit^[5*i] x ∈ torch := (switch_sub _ _ _ _ u).1
  have g (J : Dates) : nextBit^[5*i] x ∈ layers r J → i ∈ allot (p ∘ r) J := by
    intro h
    have q : 5*i ∈ Diary nextBit x (layers r J) := ⟨by omega,h⟩
    rw [across_layers y] at q
    obtain ⟨n,e,p',z⟩ := q.2
    exact ⟨n,e,Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 5) p',fun b => z (mul_dvd_mul_left _ b)⟩
  rcases either_layer v a (cut_transverse y _ (by omega : 0 < 5*i)) with d|d
  · rw [bandColour,if_pos (g _ d)]
    exact (switch_layer v.2.1 d).mp u
  have j := g _ d
  have h : i ∉ allot (p ∘ r) I := fun b =>
    Set.disjoint_left.mp (allot_disjoint (frame_chain v.2.1) disjoint_compl_right) b j
  rw [bandColour,if_neg h]
  rw [switch_symm] at u
  exact (switch_layer v.2.1 d).mp u

end
end Lens

#print axioms Lens.repeat_reading
#print axioms Lens.side_readable
#print axioms Lens.frame_chain
#print axioms Lens.band_lamp
