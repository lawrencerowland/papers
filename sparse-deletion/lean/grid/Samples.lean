import BoxDensities
open Function Set
open scoped BigOperators Classical
noncomputable section
namespace FiniteSums
variable {I J K X Y : Type} [Fintype I] [Fintype J] [Fintype K]
variable [AddCommMonoid X] [AddCommMonoid Y]
variable {P Q : X → Prop} {r m n k : ℕ} {A B : Set ℕ} {δ ε : ℝ}

/- Positive upper Banach density, tested on all finite samples, including
   samples with repetitions. On finite powers of ℕ this is the box test. -/
def often (P : X → Prop) := ∃ δ : ℝ, 0 < δ ∧
  ∀ (I : Type) [Fintype I] [Nonempty I] (u : I → X),
    ∃ b : X, δ ≤ mean (fun i => bit (P (b + u i)))

theorem often.mono (p : often P) (d : ∀ x, P x → Q x) : often Q := by
  obtain ⟨δ,h,p⟩ := p
  refine ⟨δ,h,?_⟩
  intro I _ _ u
  obtain ⟨b,w⟩ := p I u
  exact ⟨b,w.trans (mean_mono fun _ => bit_mono (d _))⟩

theorem often.has (p : often P) : ∃ x, P x := by
  obtain ⟨δ,h,p⟩ := p
  obtain ⟨b,w⟩ := p Unit 0
  simp only [Pi.zero_apply,add_zero,mean_const] at w
  refine ⟨b,?_⟩
  by_contra d
  exact (not_le_of_gt h) (w.trans_eq (no d))

theorem often.push (p : often P) (f : X → Y) (a : ∀ x y, f (x+y) = f x + f y)
    (s : Surjective f) {R : Y → Prop} (t : ∀ x, P x → R (f x)) : often R := by
  obtain ⟨δ,h,p⟩ := p
  refine ⟨δ,h,?_⟩
  intro I _ _ u
  choose v k using fun i => s (u i)
  obtain ⟨b,w⟩ := p I v
  refine ⟨f b,w.trans (mean_mono fun i => bit_mono ?_)⟩
  intro hc
  simpa only [a,k] using t _ hc

theorem bad_sample (p : ¬often P) (h : 0 < δ) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (u : I → X),
      ∀ b : X, mean (fun i => bit (P (b + u i))) < δ := by
  by_contra! n
  exact p ⟨δ,h,n⟩

theorem often.either (p : often (fun x => P x ∨ Q x)) : often P ∨ often Q := by
  by_contra! e
  obtain ⟨δ,h,p⟩ := p
  obtain ⟨I,fi,ni,u,g⟩ := bad_sample e.1 (show 0 < δ/3 by linarith)
  obtain ⟨J,fj,nj,v,k⟩ := bad_sample e.2 (show 0 < δ/3 by linarith)
  obtain ⟨b,w⟩ := p (I × J) (fun ij => u ij.1 + v ij.2)
  let F := fun i j => bit (P (b + v j + u i))
  let G := fun i j => bit (Q (b + u i + v j))
  have d : δ ≤ mean (fun ij : I × J => F ij.1 ij.2 + G ij.1 ij.2) := by
    refine w.trans (mean_mono ?_)
    rintro ⟨i,j⟩
    dsimp only [F,G]
    rw [←add_assoc,add_right_comm b (v j)]
    by_cases x : P (b + u i + v j)
    · rw [yes x]
      exact (bit_le _).trans (le_add_of_nonneg_right (bit_nonneg _))
    simp only [or_iff_right x,no x,zero_add,le_refl]
  rw [mean_add,mean_pairs,mean_pairs] at d
  have c : mean (fun i => mean (F i)) ≤ δ/3 := by
    rw [mean_switch]
    exact mean_le (fun j => (g (b+v j)).le)
  have a : mean (fun i => mean (G i)) ≤ δ/3 := mean_le (fun i => (k (b+u i)).le)
  change δ ≤ mean (fun i => mean (F i)) + mean (fun i => mean (G i)) at d
  linarith

theorem often.choose {R : I → X → Prop} (p : often (fun x => ∃ i, R i x)) :
    ∃ i, often (R i) := by
  suffices t : ∀ s : Finset I, often (fun x => ∃ i ∈ s, R i x) → ∃ i, often (R i) from
    t Finset.univ (by simpa using p)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro v
    obtain ⟨_,i,c,_⟩ := v.has
    simp at c
  | @insert i s _ ih =>
    intro v
    have u : often (fun x => R i x ∨ ∃ j ∈ s, R j x) := by simpa using v
    exact u.either.elim (fun a => ⟨i,a⟩) ih

theorem often.remove (p : often P) (h : ¬often Q) : often (fun x => P x ∧ ¬Q x) :=
  (often.either (Q:=Q) (P:=fun x => P x ∧ ¬Q x)
    (p.mono fun x a => (em (Q x)).symm.imp_left (And.intro a))).resolve_right h


end FiniteSums

#print axioms FiniteSums.often.mono
#print axioms FiniteSums.often.has
#print axioms FiniteSums.often.push
#print axioms FiniteSums.bad_sample
#print axioms FiniteSums.often.either
#print axioms FiniteSums.often.choose
#print axioms FiniteSums.often.remove
