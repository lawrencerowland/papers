import Detours.BankFull

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Bank


open Waves Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

open Fieldwork
variable {A Ω : Type}

abbrev Meter (A : Type) := A → Bool ⊕ (ℝ × (Line → A)) ⊕ (ℝ × (Set Plane → A))

def ask (M : Meter A) (f : Plane → ℝ) : ℕ → A → Option Bool
  | 0,_ => none
  | n+1,s => match M s with
    | .inl b => some b
    | .inr (.inl (x,k)) => ask M f n (k (readLine f x))
    | .inr (.inr (a,k)) => ask M f n (k (Water.Detour.dry f a))

def report (M : Meter A) (i : Ω → A) (f : Plane → ℝ) (b : Bool) : Set Ω :=
  {seed | ∃ n, ask M f n (i seed) = some b}

/- On this family we may answer a query at 400 from the common map.
A dummy column read counts the step and keeps stopping times equal. -/
def limited (M : Meter A) (f : Plane → ℝ) : Machine A := fun s =>
  match M s with
  | .inl b => .inl b
  | .inr (.inl (x,k)) => .inr (.inl (x,k))
  | .inr (.inr (a,k)) =>
    if h : a = 400 then .inr (.inl (0,fun _ => k (Water.Detour.dry f 400)))
    else .inr (.inr (⟨a,h⟩,k))

theorem simulate (M : Meter A) (f g : Plane → ℝ)
    (he : Water.Detour.dry g 400 = Water.Detour.dry f 400) (n : ℕ) (s : A) :
    run (limited M f) g n s = ask M g n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rcases hm : M s with b | ⟨x,k⟩ | ⟨a,k⟩
    · simp [run,ask,limited,hm]
    · simp [run,ask,limited,hm,ih]
    · by_cases ha : a = 400
      · simp [run,ask,limited,hm,ha,he,ih]
      · simp [run,ask,limited,hm,ha,ih]

theorem readout (M : Meter A) (i : Ω → A) (f g : Plane → ℝ)
    (he : Water.Detour.dry g 400 = Water.Detour.dry f 400) (b : Bool) :
    verdict (limited M f) i g b = report M i g b := by
  simp only [verdict,report,simulate M f g he]

theorem test (f : Plane → ℝ) (G : ℕ → Plane → ℝ)
    (h400 : ∀ k, Water.Detour.dry (G k) 400 = Water.Detour.dry f 400)
    (hx : ∀ x : ℝ, ∀ᶠ k in atTop, readLine (G k) x = readLine f x)
    (hw : ∀ ε > (0:ℝ), ∀ᶠ k in atTop, (∀ p, |G k p - f p| < ε) ∧
        ∀ a, ε ≤ |a-400| → Water.Detour.dry (G k) a = Water.Detour.dry f a)
    (Ω A : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : Meter A) (i : Ω → A)
    (hm : ∀ k, MeasurableSet (report M i (G k) false)) :
    μ (report M i f true) ≤ 1/2 ∨ ∀ᶠ k in atTop, μ (report M i (G k) false) < 1/2 := by
  have h := Descent.infer f G hx hw Ω A μ (limited M f) i (fun k => by
    rw [readout M i f (G k) (h400 k)]
    exact hm k)
  rw [readout M i f f rfl] at h
  exact h.imp_right fun h' => h'.mono fun k hk => by
    rwa [readout M i f (G k) (h400 k)] at hk

end Bank
end Detours
