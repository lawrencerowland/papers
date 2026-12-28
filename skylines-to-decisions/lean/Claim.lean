import Landscape.Main

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map Route
open Detours.Descent (Account)
open Landscape
namespace Paper

variable {F : TerrainSet} {N : Ruler} {b r : ℝ}

theorem climb (ha : ∀ f ∈ F, Admissible f) :
    Defensible N F b r ↔
    ∃ d, ∃ T : Journey N P Q d, ∀ f ∈ F,
      climbsAtMost f T b ∧ ∀ e, ∀ U : Journey N P Q e, climbsAtMost f U b → d ≤ r*e :=
  recommendation_iff ha

theorem minimum_shared (hne : F.Nonempty) (hc : ∀ f ∈ F, Continuous f)
    (ok : ∃ d, Shared N F b d) :
    IsLeast {d | Shared N F b d} (sInf {d | Shared N F b d}) :=
  shared_attained hne hc ok

theorem guarantee (hne : F.Nonempty) (hc : ∀ f ∈ F, Continuous f) (hr : 1 ≤ r) :
    Defensible N F b r ↔
    (∃ d, Shared N F b d) ∧ sInf {d | Shared N F b d} ≤ r * sInf (Possible N F b) :=
  criterion hne hc hr

theorem finite_selection (hne : F.Nonempty) (hc : ∀ f ∈ F, Continuous f) :
    Defensible N F b r ↔
    ∀ G : TerrainSet, G ⊆ F → G.Finite → G.Nonempty → Defensible N G b r :=
  finite_test hne hc

theorem two_maps :
    (∃ f g : Plane → ℝ, f ≠ g ∧ Admissible f ∧ Admissible g ∧
      bestPass f = 400 ∧ bestPass g = 400 ∧
      Measure.map f ground = Measure.map g ground ∧
      (∀ x ∈ strip, sSup (columnValues f x) = sSup (columnValues g x)) ∧
      (∀ N d b, fitsR N f d b ↔ fitsR N g d b) ∧
      (∀ N, fitsR N f 5 400 ∧ fitsR N g 5 400) ∧
      (∀ N b, (∃ d, fitsR N f d b) ↔ 400 ≤ b) ∧
      (∀ N b, 400 ≤ b → ∃ d, shortestR N f b d ∧ shortestR N g b d) ∧
      (∀ N b, (∃ d, Shared N {f,g} b d) ↔ 412 ≤ b) ∧
      (∀ N b r, 1 ≤ r → (Defensible N {f,g} b r ↔ 412 ≤ b))) :=
  Landscape.pair

theorem any_size (n : ℕ) (hn : 2 ≤ n) :
    (∃ F : TerrainSet, F.Finite ∧ F.ncard = n ∧
      (∀ f ∈ F, Admissible f ∧ bestPass f = 400 ∧
        ∀ b d, shortestR coordinate f b d ↔ 400 ≤ b ∧ d = 4) ∧
      (∀ f ∈ F, ∀ g ∈ F, ∀ x ∈ strip,
        sSup (columnValues f x) = sSup (columnValues g x)) ∧
      (∀ G : TerrainSet, G ⊂ F → ∀ b, 400 ≤ b → Defensible coordinate G b 1) ∧
      (∀ N b d, Shared N F b d → 412 ≤ b) ∧
      (∀ b r, 1 ≤ r → (Defensible coordinate F b r ↔ 412 ≤ b)) ∧
      (∀ G : TerrainSet, G ⊂ F → ∀ N : Ruler, ∀ b r, 400 ≤ b → 1 ≤ r →
        2 ≤ r*N.diag → Defensible N G b r)) :=
  Many.example_family n hn

open Landscape.Many

theorem valley :
    (∀ V : Valley, Admissible (base V) ∧
        ∀ x ∈ strip, sSup (columnValues (base V) x) =
          edge x * max (top (-1) x) (top 1 x)) ∧
    (∀ N : Ruler, ∀ a : ℝ, |a| ≤ 1.6 →
      ∃ T : Journey N P Q (|a+1|+1+(1+|1-a|)), T.go (|a+1|+1) = (a,0) ∧
        ∀ (V : Valley) (b : ℝ), climbsAtMost (base V) T b ↔ 800 - V.height a ≤ b) :=
  Many.valley_lemma

theorem no_bound (k : ℕ) :
    ∃ F : TerrainSet, F.Finite ∧ F.Nonempty ∧ (∀ f ∈ F, Admissible f) ∧
      (∀ G : TerrainSet, G ⊆ F → G.ncard ≤ k → Defensible coordinate G 400 1) ∧
      ¬ Defensible coordinate F 400 1 :=
  Many.no_uniform k

end Paper
