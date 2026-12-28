import SameOrigin
open Function Set
open scoped BigOperators Classical
noncomputable section
namespace FiniteSums
variable {I J K X Y : Type} [Fintype I] [Fintype J] [Fintype K]
variable [AddCommMonoid X] [AddCommMonoid Y]
variable {P Q : X → Prop} {r m n k : ℕ} {A B : Set ℕ} {δ ε : ℝ}
variable {p q : X → ℤ} {f : I → X → ℤ} {G : Tests}
open MeasureTheory
variable {W : Type} [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
variable {T : W → W} {l : W → ℝ} {u : I → ℤ} {a : ℝ}

/- Append one new variable and allow all the signed offsets together. -/
def extendBy (P : X → Prop) (A : Set ℕ) (f : I → X → ℤ) (w : X × ℕ) :=
  P w.1 ∧ ∀ i, readAt A ((w.2:ℤ) + f i w.1)

theorem append_time (s : MeasurePreserving T μ μ) (w : Word A T l)
    (p : often P) (d : 0 < a)
    (h : ∀ x, P x → a ≤ score μ T l (fun i => f i x)) :
    often (extendBy P A f) := by
  obtain ⟨δ,b,p⟩ := p
  refine ⟨a*δ/2,by positivity,?_⟩
  intro J _ _ z
  obtain ⟨x,t⟩ := p J (fun j => (z j).1)
  let R := fun j => P (x + (z j).1)
  let v := fun j i => f i (x + (z j).1)
  have bound : a*δ/2 < mean (fun j => bit (R j) * score μ T l (v j)) := by
    have u : a * δ / 2 < a * δ := half_lt_self (by positivity)
    apply u.trans_le
    apply le_trans (mul_le_mul_of_nonneg_left t d.le)
    rw [← mean_mul]
    apply mean_mono
    intro j
    change a * bit (R j) ≤ bit (R j) * _
    by_cases e : R j
    · rw [yes e,mul_one,one_mul]
      exact h _ e
    rw [no e,zero_mul,mul_zero]
  obtain ⟨c,m⟩ := signed_copy s w R v (fun j => (z j).2) bound
  refine ⟨(x,c),m.trans (mean_mono fun j => bit_mono ?_)⟩
  rintro ⟨r,g⟩
  exact ⟨r,fun i => by simpa only [Prod.snd_add,Prod.fst_add,Nat.cast_add,v] using g i⟩

def allIn (D : Set ℤ) (f : I → X → ℤ) (x : X) := ∀ i, f i x ∈ D

theorem sufficient_times (s : MeasurePreserving T μ μ) (w : Word A T l)
    (d : 0 < a) {D : Set ℤ}
    (bad : ¬often (fun x => allIn D f x ∧ score μ T l (fun i => f i x) < a))
    (p : often (fun x => P x ∧ allIn D f x)) :
    often (extendBy P A f) := by
  have t := p.remove bad
  have u := append_time (f:=f) s w t d
    (fun x q => le_of_not_gt fun h => q.2 ⟨q.1.2,h⟩)
  exact u.mono (fun x q => ⟨q.1.1.1,q.2⟩)

theorem extendBy.mono (p : ∀ x, P x → Q x) (q : A ⊆ B) :
    ∀ w, extendBy P A f w → extendBy Q B f w := by
  rintro w ⟨t,h⟩
  refine ⟨p _ t,fun i => ?_⟩
  obtain ⟨n,b,e⟩ := h i
  exact ⟨n,q b,e⟩


end FiniteSums

#print axioms FiniteSums.append_time
#print axioms FiniteSums.sufficient_times
#print axioms FiniteSums.extendBy.mono
