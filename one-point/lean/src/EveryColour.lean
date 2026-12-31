import ClosedMenu
/-! Simultaneous sharp failure. One point suffices on every input, yet any countable family of valid Borel choices of comparison sets must all screen every colour at some common input where a prescribed colour is compulsory. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {x : Script} {z : Hue} {h : Script → Word}
variable [Layout] {f : Script → Tape} {M : Reports}

theorem all_at_once (w : fixedFamily f) (v : transparentReports M)
    (a : ∀ i x, IsClosed (M i x) ∧ available nextBit torch screen (f x) (M i x))
    (b : byBits h) :
    ∃ x, compulsory (f x) (paintWord (h x)) ∧ ∀ i, M i x = univ := by
  obtain ⟨x,e⟩ := forces w (missing_choice v b)
  have g (i) : paintWord (chooseDigit M h x) ∈ M i x := by
    obtain ⟨K,u,l,r⟩ := (a i x).2
    exact r (e.2 K u l)
  obtain ⟨y,q⟩ := no_missing h g
  rw [q] at e
  exact ⟨x,e,fun i => entire_report (a i x).1 (y i)⟩

theorem all_even_given (w : fixedFamily f) (v : transparentReports M)
    (a : ∀ i x, IsClosed (M i x) ∧ available nextBit torch screen (f x) (M i x)) (z : Hue) :
    ∃ x, compulsory (f x) z ∧ ∀ i, M i x = univ := by
  obtain ⟨x,b,d⟩ := all_at_once w v a (h:=fun _ => spell z) (fun i => MeasurableSet.const _)
  rw [spells] at b
  exact ⟨x,b,d⟩

theorem entire_carriers (w : fixedFamily f) (K : ℕ → Script → Set Tape)
    (v : ∀ i j, MeasurableSet {x | sample j ∈ screen '' K i x})
    (a : ∀ i x, K i x ⊆ torch ∧ Chorus.carries nextBit (f x) (K i x)) (z : Hue) :
    ∃ x, compulsory (f x) z ∧ ∀ i, screen '' K i x = univ := by
  apply all_even_given (M:=fun i x => screen '' K i x) w v _ z
  exact fun i x => ⟨((a i x).2.1.isCompact.image screen_cont).isClosed,
    _,(a i x).1,(a i x).2,Subset.rfl⟩

theorem predict_and_cover (w : fixedFamily f) (v : transparentReports M)
    (a : ∀ i x, IsClosed (M i x) ∧ available nextBit torch screen (f x) (M i x))
    {F : Forecast} (e : consistentWeights F) :
    ∃ x b, compulsory (f x) (paintWord b) ∧ (∀ i, M i x = univ) ∧
      (∀ n, F x (history b n) ≤ (1/2:ℝ)^n) ∧ ∀ r : ℝ, 0 < r → ∃ n, F x (history b n) < r := by
  obtain ⟨x,d,q⟩ := all_at_once w v a (foil_borel (bet_borel e))
  exact ⟨x,_,d,q,lose_every_bet e x,fun _ => arbitrarily_small e x⟩
end
end Lens

#print axioms Lens.all_at_once
#print axioms Lens.all_even_given
#print axioms Lens.entire_carriers
#print axioms Lens.predict_and_cover
