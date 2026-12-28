import Extension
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
variable {g : W → ℝ} {N : Set (Set ℤ)}

/- Signed versions of the external finite-factor data. The list of
   shifts can have repeated values. The marked set belongs to a single
   finite factor, chosen before the bound c on its returns is known. -/
def signedStages (N : Set (Set ℤ)) (μ : Measure W) (T : W → W) (g : W → ℝ) :=
  ∀ a : ℝ, 0 < a → 0 < (∫ x, high g a x ∂μ) → ∀ ε : ℝ, 0 < ε →
    ∃ k d, Gate μ T g a ε k d ∧
      ∀ (I : Type) [Fintype I], ∃ D ∈ N, ∃ c : ℝ, 0 < c ∧
        ∀ u : I → ℤ, (∀ i, u i ∈ D) → c ≤ score μ T k u

theorem signedStages.lower (I : Type) [Fintype I] [Nonempty I]
    (p : signedStages N μ T g) (s : MeasurePreserving T μ μ)
    (w : posObs g) (t : 0 < ∫ x, g x ∂μ) :
    ∃ D ∈ N, ∃ b : ℝ, 0 < b ∧ ∀ u : I → ℤ, (∀ j, u j ∈ D) →
      b ≤ score μ T g u := by
  obtain ⟨a,z,h⟩ := level w.1 t
  have m : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  let ε := (1/2:ℝ) / Fintype.card I
  have b : 0 < ε := div_pos (by norm_num) m
  have e : (Fintype.card I : ℝ) * ε ≤ 1/2 := (mul_div_cancel₀ _ m.ne').le
  obtain ⟨k,d,y,o⟩ := p a z h ε b
  obtain ⟨D,u,c,v,j⟩ := o I
  refine ⟨D,u,a ^ Fintype.card I * (c/2),by positivity,fun q r => ?_⟩
  let i := (Fintype.equivFin I).symm
  have l := y.lower s w z (forwardTimes q ∘ i) e
  rw [reindex_pattern i T g _,reindex_pattern i T k _] at l
  exact le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (j q r) (by norm_num)) (pow_nonneg z.le _)) l

/- A one-sided approximation is intentional. Identical polynomials
   may be coalesced for the indicator l. If repeated after projection,
   a projected factor g in [0,1] only decreases the product. -/
structure PolyInput (N : Set (Set ℤ)) (A : Set ℕ) (f : I → X → ℤ) where
  space : Type
  [ms : MeasurableSpace space]
  μ : Measure space
  [prob : IsProbabilityMeasure μ]
  T : space → space
  s : MeasurePreserving T μ μ
  l : space → ℝ
  word : Word A T l
  g : space → ℝ
  nice : posObs g
  positive : 0 < ∫ x, g x ∂μ
  marks : signedStages N μ T g
  estimate : ∀ ε : ℝ, 0 < ε → ¬often (fun v : X =>
    score μ T l (fun i => f i v) + ε < score μ T g (fun i => f i v))

attribute [instance] PolyInput.ms PolyInput.prob

theorem PolyInput.step [Nonempty I] (a : PolyInput N A f)
    (h : ∀ D ∈ N, often (fun x => P x ∧ allIn D f x)) : often (extendBy P A f) := by
  obtain ⟨D,r,b,d,t⟩ := a.marks.lower I a.s a.nice a.positive
  apply sufficient_times a.s a.word (half_pos d) _ (h D r)
  intro z
  apply a.estimate _ (half_pos d)
  apply z.mono
  intro v y
  have e := t (fun i => f i v) y.1
  linarith only [y.2,e]


end FiniteSums

#print axioms FiniteSums.signedStages.lower
#print axioms FiniteSums.PolyInput.step
