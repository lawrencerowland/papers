import Detours.AreaTests

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal symmDiff
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Readings

open Waves Collection

open Water.Last

/-- Agreement with the reference, with arbitrary numbers of floor tests.
The budget is the same for all yes/no tests. -/
def compatible (M : Set (ℝ × ℝ≥0)) (T : Set ℝ) (P : Finset ℝ)
    (m : ℕ) (ε d : ℝ) (g : Plane → ℝ) :=
  Admissible g ∧ bestPass g = 400 ∧ same g (Last.hill 0) ∧
  fits M g (Last.hill 0) ∧ answers T g (Last.hill 0) d ∧
  (∀ x ∈ P, ∀ y : ℝ, g (x,y) = Last.hill 0 (x,y) ∧
    ∀ j : ℕ, iteratedFDeriv ℝ j g (x,y) = iteratedFDeriv ℝ j (Last.hill 0) (x,y)) ∧
  closeThrough m ε g (Last.hill 0) ∧ (∀ p, |g p - Last.hill 0 p| < ε)

variable {M : Set (ℝ × ℝ≥0)} {T : Set ℝ} {B : ℝ → ℝ}
  {m : ℕ} {ε d : ℝ} {P : Finset ℝ} {g : Plane → ℝ}

theorem accepts_reference (M : Set (ℝ × ℝ≥0)) (T : Set ℝ) (P : Finset ℝ)
    (m : ℕ) (d : ℝ) (he : 0 < ε) :
    compatible M T P m ε d (Last.hill 0) := by
  refine ⟨(Last.outcome 0).1,(Last.outcome 0).2.2.1,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨rfl,fun _ _ _ _ => rfl,⟨fun _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩⟩
  · intro q _
    simp
  · exact fun _ _ => Iff.rfl
  · exact fun _ _ _ => ⟨rfl,fun _ => rfl⟩
  · intro j _ p _
    rw [sub_self,norm_zero]
    exact he
  · intro p
    rw [sub_self,abs_zero]
    exact he

theorem settles (hd : crosses (Last.hill 0) 400 d)
    (h : accurate M 400 ∨ fromBelow T 400)
    (hg : compatible M T P m ε d g) : crosses g 400 d :=
  (equal_answers hg.1 (Last.outcome 0).1 (by constructor <;> norm_num) h
    hg.2.2.2.1 hg.2.2.2.2.1).mpr hd

/-- With two gaps even *all* budget answers on the tested levels can
be reproduced by one example with no continuous crossing. -/
theorem misses (h : ¬ accurate M 400) (h' : ¬ fromBelow T 400)
    (P : Finset ℝ) (m : ℕ) (he : 0 < ε)
    (hB : Tendsto B (𝓝[>] 0) atTop) :
    ∃ g, (∀ d : ℝ, compatible M T P m ε d g) ∧
      ContinuousOn (L g) (Ioi 0) ∧ link g 400 ∧ 400 ∉ floors g ∧
      Tendsto (L g) (𝓝[>] 0) atTop ∧
      Tendsto (fun δ => L g δ / B δ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨r,hr,hacc⟩ := accepts h h'
  let G := later (steps B)
  have hm := room_mono B
  have hs := few_steps B
  have hP : ∀ᶠ k : ℕ in atTop, ∀ x ∈ P, ∀ y : ℝ, G k (x,y) = Last.hill 0 (x,y) ∧
      ∀ j : ℕ, iteratedFDeriv ℝ j (G k) (x,y) = iteratedFDeriv ℝ j (Last.hill 0) (x,y) :=
    (eventually_all_finset _).2 (fun x _ => eventually_equal hm hs x)
  obtain ⟨k,hk,hk',h₁,h₂,_⟩ := (hP.and ((eventually_close hm hs m he).and
    ((ultimately_local hm hr).and (eventually_agrees hm hs he)))).exists
  obtain ⟨hg,hg',hg'',hu,hl,hn,hv,hw⟩ := later_work hB k
  obtain ⟨hfit,ht⟩ := hacc _ _ hg' (Last.outcome 0).2.2.1 h₁
  exact ⟨G k,fun d => ⟨hg,hg',hg'',hfit,ht d,hk,hk',h₂⟩,hu,hl,hn,hv,hw⟩

theorem criterion (M : Set (ℝ × ℝ≥0)) (T : Set ℝ) (P : Finset ℝ)
    (m : ℕ) (he : 0 < ε) (hd : crosses (Last.hill 0) 400 d) :
    (accurate M 400 ∨ fromBelow T 400) ↔
      ∀ g, compatible M T P m ε d g → ∃ D, crosses g 400 D := by
  constructor
  · exact fun h _ hg => ⟨d,settles hd h hg⟩
  intro h
  by_contra H
  obtain ⟨g,hg,_,_,hn,_⟩ := misses (not_or.mp H).1 (not_or.mp H).2 P m he
    (show Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] 0) atTop from tendsto_inv_nhdsGT_zero)
  obtain ⟨D,hD⟩ := h g (hg d)
  exact hn (on_foot hD)
end Readings
end Detours
