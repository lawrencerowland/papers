import AllSettingsSurvey
/-! Choose a minimal left ideal inside arbitrarily deep common neutral runs. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable [Layout] {k l i j a b r n m t : ℕ} {z g h : Hue} {s : Word} {A B : Bank}
variable {u v : Tag} {K U V : Set Tape} {x y : Tape} {P : Inside.Beta} {L : Set Inside.Beta}

def calmTimes (a : ℕ) : Inside.Days :=
  {j | ∀ t : ℕ, j.val = 5*t → ∀ i < a, ∀ u v : Tag, reel u (t+i) = reel v (t+i)}

theorem calm_ideal : ∃ L, Inside.minimalLeft L ∧ ∀ q ∈ L, ∀ n, calmTimes n ∈ q := by
  apply Inside.together
  intro F
  apply Inside.intervals_iff.mp
  intro k N
  let m := F.sup id + k + N + 1
  have e : F.sup id + k + N < p m := by have := grows m; dsimp [m] at *; omega
  refine ⟨5*p m,by omega,fun r l h => mem_iInter₂.mpr (fun a d t w i b u v => ?_)⟩
  have z : a ≤ F.sup id := Finset.le_sup (f:=id) d
  have v' : t+i = p m*1+(t+i-p m) := by omega
  have g' : t+i-p m < p m := by omega
  rw [v',neutral u g',neutral v g']

theorem calm_step (e : P+P = P) (a : ∀ n, calmTimes n ∈ P) (n : ℕ) :
    ∀ᶠ j : ℕ+ in P, ∃ t, j.val = 5*t ∧ p n ∣ t ∧
      ∀ i < n, ∀ u v : Tag, reel u (t+i) = reel v (t+i) := by
  have z := Inside.divisibility e (clock_pos n)
  filter_upwards [z,a n] with j v w
  obtain ⟨t,f⟩ := v
  have l : j.val = 5*(p n*t) := by rw [f,clockSize,mul_assoc]
  exact ⟨_,l,dvd_mul_right _ _,w _ l⟩

theorem return_calm (e : P+P=P) (a : ∀ n, calmTimes n ∈ P)
    (h : tapeWorks A K) (x₀ : travel nextBit P (beginTape A) ∈ K) (n : ℕ) :
    ∀ᶠ j : ℕ+ in P, ∃ t, j.val = 5*t ∧ p n ∣ t ∧ ¬slot t ∧
      ∀ i < n, ∀ u v : Tag, reel u (t+i) = reel v (t+i) := by
  obtain ⟨k,W,o,b,_,f⟩ := free_gate h
  have r := (travel_at nextBit P (beginTape A)).eventually (o.eventually_mem (b x₀))
  filter_upwards [calm_step e a (k+n), r] with j v w
  obtain ⟨t,d,q,l⟩ := v
  change nextBit^[j.val] (beginTape A) ∈ W at w
  rw [d] at w
  exact ⟨t,d,dvd_trans (divides (Nat.le_add_left _ _)) q,
    f _ (dvd_trans (divides (Nat.le_add_right _ _)) q) w,
    fun i b₀ => l i (by omega)⟩

end
end Lens

#print axioms Lens.calm_ideal
#print axioms Lens.calm_step
#print axioms Lens.return_calm
