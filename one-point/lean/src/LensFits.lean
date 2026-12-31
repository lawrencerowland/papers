import LensLamp
/-! What a putative witness can cover at one fixed colour precision. The extra mask is arbitrary and independent at each rank. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]
variable {W : Dates} {R : ℕ → Set (Chips n)}

def moves (d : Chips n) (C : Finset (Chips n)) := C.image (fun x => d+x)

theorem moves_size (d : Chips n) (C : Finset (Chips n)) : (moves d C).card = C.card :=
  Finset.card_image_of_injective _ fun _ _ e => add_left_cancel e

def compatible (R : ℕ → Set (Chips n)) (u : Tag) (f : Hue) (C : Finset (Chips n)) (t : ℕ) :=
  (reel u t).1 = true ∧ (t = 0 ∨ (reel u t).2.1 + f (rank t) = 0) ∧
  ∀ c ∈ C, take n (reel u t).2.2+c ∈ R t

def fits (R : ℕ → Set (Chips n)) (W : Dates) (C : Finset (Chips n)) :=
  ∃ u f, ∀ t ∈ W, compatible R u f C t

def accepts (R : Set (Chips n)) (C : Finset (Chips n)) (e : Frame) :=
  clear e ∧ ∀ c ∈ C, take n e.2.2+c ∈ R

def arises (A : Bank) (R : ℕ → Set (Chips n)) (W : Dates) (C : Finset (Chips n)) :=
  ∀ k, ∃ t, p k ∣ t ∧ ∀ i < p k, i ∈ W → accepts (R i) C (reel (dark A) (t+i))

abbrev Candidate (n : ℕ) := Tag × Hue × Chips n
variable {C : Finset (Chips n)}

def agreeing (R : ℕ → Set (Chips n)) (C : Finset (Chips n)) (t : ℕ) :=
  {y : Candidate n | compatible R y.1 y.2.1 (moves y.2.2 C) t}

theorem closed_choice (R : ℕ → Set (Chips n)) (C : Finset (Chips n)) (t : ℕ) :
    IsClosed (agreeing R C t) := by
  let U := {x : (Bool × Digit × Chips n) × Digit × Chips n |
    x.1.1 = true ∧ (t = 0 ∨ x.1.2.1 + x.2.1 = 0) ∧ ∀ c ∈ moves x.2.2 C, x.1.2.2+c ∈ R t}
  let d := fun y : Candidate n => (readAt n (reel y.1 t),y.2.1 (rank t),y.2.2)
  have c : Continuous d := ((read_reel_cont n t).comp continuous_fst).prod_mk
    (((continuous_apply _).comp continuous_snd.fst).prod_mk continuous_snd.snd)
  exact (isClosed_discrete U).preimage c

theorem one_candidate (v : arises A R W C) (k : ℕ) :
    ∃ q : Candidate n, ∀ i < p k, i ∈ W → q ∈ agreeing R C i := by
  obtain ⟨t,d,h⟩ := v k
  obtain ⟨u,f,g,b⟩ := grid (dark A) d
  refine ⟨(u,f,take n g),fun i r l => ?_⟩
  have w := h i r l
  rw [b _ r,framed,←early _ r] at w
  refine ⟨w.1.1,?_,?_⟩
  · by_cases e : i=0
    · exact Or.inl e
    right
    have d := w.1.2
    simp only [turn,place,if_neg e] at d
    exact d
  · intro a p'
    obtain ⟨c,y,rfl⟩ := Finset.mem_image.mp p'
    have z := w.2 c y
    simp only [turn,map_add,add_assoc] at z
    exact z

theorem fit_limit (v : arises A R W C) : ∃ d, fits R W (moves d C) := by
  let F := fun i : ℕ => {q : Candidate n | i ∈ W → q ∈ agreeing R C i}
  have c (i : ℕ) : IsClosed (F i) := by
    by_cases w : i ∈ W
    · simpa [F,w] using closed_choice R C i
    · simp [F,w]
  have q : (univ ∩ ⋂ i, F i).Nonempty := by
    apply isCompact_univ.inter_iInter_nonempty _ c
    intro J
    obtain ⟨x,z⟩ := one_candidate v (J.sup id)
    exact ⟨x,mem_univ _,mem_iInter₂.mpr fun i e => z i
      ((Finset.le_sup (f:=id) e).trans_lt (grows _))⟩
  obtain ⟨x,_,e⟩ := q
  exact ⟨x.2.2,x.1,x.2.1,fun t => mem_iInter.mp e t⟩

end
end Lens

#print axioms Lens.moves_size
#print axioms Lens.closed_choice
#print axioms Lens.one_candidate
#print axioms Lens.fit_limit
