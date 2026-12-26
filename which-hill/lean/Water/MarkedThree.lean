import Water.FastTriplet

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}


/-! Decide a continuous crossing with the first pair. If possible,
one more preselected height determines the full dial. If impossible,
all four answers are already known. -/

def tripleDial (k H G J : ℝ) : ℝ := by
  classical
  exact if h : ∃ u ∈ Icc (97:ℝ) 100, tap k u = H ∧ tap (k+spacing) u = G ∧
    tap (k-spacing) u = J then h.choose else 99

theorem recover_three (hk : Grid k) (hu : u ∈ Icc (97:ℝ) 100) :
    alike u (tripleDial k (tap k u) (tap (k+spacing) u) (tap (k-spacing) u)) := by
  unfold tripleDial
  split
  next h =>
    obtain ⟨hv,h₁,h₂,h₃⟩ := h.choose_spec
    have he : u ≤ 199/2 ↔ h.choose ≤ 199/2 := by
      rw [← criterion hk hu,← criterion hk hv,h₁,h₂]
    rcases le_or_gt u (199/2) with ha|ha
    · have hb := he.mp ha
      left
      apply triple_unique hk ⟨hu.1,ha⟩ ⟨hv.1,hb⟩
      have hg {j : ℝ} (hj : 128 ≤ j) (h' : j = k ∨ j = k+spacing ∨ j = k-spacing)
          (hh : tap j h.choose = tap j u) : (unitShift j u)^2 = (unitShift j h.choose)^2 := by
        have hc := folded hj (visible_on hk ha h') hh.symm
        rw [unitShift,unitShift,mul_pow,mul_pow,← sq_abs (location u j⁻¹),
          ← sq_abs (location h.choose j⁻¹),hc]
      exact ⟨hg (by linarith [hk.big]) (Or.inl rfl) h₁,
        hg (by linarith [hk.big,spacing_ok.1]) (Or.inr (Or.inl rfl)) h₂,
        hg (by linarith [hk.big,spacing_ok.2]) (Or.inr (Or.inr rfl)) h₃⟩
    exact Or.inr ⟨ha,lt_of_not_ge fun hv' => ha.not_ge (he.mpr hv')⟩
  next h => exact (h ⟨u,hu,rfl,rfl,rfl⟩).elim

theorem marked_three (p : Plane) (hp : 0 < p.1) :
    ∃ k : ℝ, Grid k ∧ locationOK (p.1/2) k ∧ locationOK (p.1/2) (k+spacing) ∧
      locationOK (p.1/2) (k-spacing) ∧
      ∀ t : ℝ, film t p ≠ reference p →
        let H := film t (k⁻¹,0)
        let G := film t ((k+spacing)⁻¹,0)
        let J := film t ((k-spacing)⁻¹,0)
        (400 ∈ floors (film t) ↔ passes k H G) ∧
        alike (Compass.index t) (tripleDial k H G J) ∧
        ∀ C F D B : Prop, answers (film t) C F D B ↔
          answers (landscape (tripleDial k H G J)) C F D B := by
  have hd := half_pos hp
  obtain ⟨k,hk,h₁,h₂,h₃⟩ := grid_sites hd
  refine ⟨k,hk,h₁,h₂,h₃,fun t ht => ?_⟩
  dsimp only
  rw [measure h₁ hd (changed ht).2,measure h₂ hd (changed ht).2,measure h₃ hd (changed ht).2]
  have he := recover_three hk (index_range t)
  exact ⟨(tells _).1.trans (criterion hk (index_range t)).symm,he,
    fun _ _ _ _ => (classification _ _ _ _ _).trans (he.correct _ _ _ _)⟩

end Water.Track
