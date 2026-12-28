import Landscape.Sharp

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map Route
open Detours.Descent (Account)
open Landscape
namespace Landscape

theorem pair :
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
  ⟨east,west,different,east_ok,west_ok,east_pass,west_pass,(turn_law east_ok).symm,
    fun _ hx => sky_equal hx,record east_ok,fun N => ⟨east_fits N,west_fits N⟩,
    individual,values,first_shared,fun N b _ hr => cliff N b hr⟩

namespace Many

theorem transfer {G : TerrainSet} {N : Ruler} {b r : ℝ}
    (h : Shared coordinate G b 4) (hr : 1 ≤ r) (hc : 2 ≤ r*N.diag) :
    Defensible N G b r := by
  obtain ⟨T,hT⟩ := h
  let U : Journey N P Q 4 :=
    { go := T.go
      nonneg := T.nonneg
      start := T.start
      stop := T.stop
      inside := T.inside
      speed := fun s t hst => (N.upper _ _).trans (T.speed s t hst) }
  rw [split_choice]
  refine ⟨4,⟨U,hT⟩,?_⟩
  rintro e ⟨f,_,he⟩
  linarith [mul_le_mul_of_nonneg_left (direct_distance he) (show 0 ≤ r by linarith)]

theorem example_family (n : ℕ) (hn : 2 ≤ n) :
    (∃ F : TerrainSet, F.Finite ∧ F.ncard = n ∧
      (∀ f ∈ F, Admissible f ∧ bestPass f = 400 ∧
        ∀ b d, shortestR coordinate f b d ↔ 400 ≤ b ∧ d = 4) ∧
      (∀ f ∈ F, ∀ g ∈ F, ∀ x ∈ strip,
        sSup (columnValues f x) = sSup (columnValues g x)) ∧
      (∀ G : TerrainSet, G ⊂ F → ∀ b, 400 ≤ b → Defensible coordinate G b 1) ∧
      (∀ N b d, Shared N F b d → 412 ≤ b) ∧
      (∀ b r, 1 ≤ r → (Defensible coordinate F b r ↔ 412 ≤ b)) ∧
      (∀ G : TerrainSet, G ⊂ F → ∀ N : Ruler, ∀ b r, 400 ≤ b → 1 ≤ r →
        2 ≤ r*N.diag → Defensible N G b r)) := by
  refine ⟨family n,finite_range _,family_size n,?_,?_,
    fun _ hG _ hb => best_shared (proper hG hb) le_rfl,fun _ _ _ h => no_walk hn h,
    fun b _ hr => threshold hn b hr,
    fun _ hG _ _ _ hb hr hc => transfer (proper hG hb) hr hc⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨valid _,pass_value hn i,menu hn i⟩
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _ hx
  exact same_sky i j hx

theorem valley_lemma :
    (∀ V : Valley, Admissible (base V) ∧
        ∀ x ∈ strip, sSup (columnValues (base V) x) =
          edge x * max (top (-1) x) (top 1 x)) ∧
    (∀ N : Ruler, ∀ a : ℝ, |a| ≤ 1.6 →
      ∃ T : Journey N P Q (|a+1|+1+(1+|1-a|)), T.go (|a+1|+1) = (a,0) ∧
        ∀ (V : Valley) (b : ℝ), climbsAtMost (base V) T b ↔ 800 - V.height a ≤ b) := by
  constructor
  · intro V
    refine ⟨valid V,fun x hx => ?_⟩
    have he : 0 ≤ edge x := by
      by_cases hz : x = -2 ∨ x = 2
      · exact (edge_zero hz).ge
      exact (edge_pos ⟨lt_of_le_of_ne hx.1 (Ne.symm (not_or.mp hz).1),
        lt_of_le_of_ne hx.2 (not_or.mp hz).2⟩).le
    rw [(roof V hx).csSup_eq]
    simp only [base,(rows V x).2.1,(rows V x).2.2.2.1,mul_max_of_nonneg _ _ he]
  intro N a ha
  have hw : a ∈ Icc (-1.6:ℝ) 1.6 := abs_le.mp ha
  obtain ⟨A,hA⟩ := (cross_in hw).join (middle_in hw)
  obtain ⟨B,hB⟩ := (middle_out hw).join (cross_out hw)
  let T : Journey N P Q (|a+1|+1+(1+|1-a|)) :=
    { go := (A.join B).go
      nonneg := (A.join B).nonneg
      start := (A.join B).start
      stop := (A.join B).stop
      inside := (A.join B).inside
      speed := fun s t hst => (N.upper _ _).trans ((A.join B).speed s t hst) }
  have hit : T.go (|a+1|+1) = (a,0) := by
    simp [T,Journey.join,A.stop]
  refine ⟨T,hit,fun V b => ?_⟩
  rw [← ascent_iff (valid V)]
  constructor
  · intro hb
    have p := cost_at (valid V) hb
      (show |a+1|+1 ∈ Icc (0:ℝ) (|a+1|+1+(1+|1-a|)) from
        ⟨A.nonneg,le_add_of_nonneg_right B.nonneg⟩)
    rwa [hit,row_mid,edge_one ha,one_mul] at p
  intro hb
  exact (join_bill (hA V) (hB V)).bigger (by linarith)

theorem no_uniform (k : ℕ) :
    ∃ F : TerrainSet, F.Finite ∧ F.Nonempty ∧ (∀ f ∈ F, Admissible f) ∧
      (∀ G : TerrainSet, G ⊆ F → G.ncard ≤ k → Defensible coordinate G 400 1) ∧
      ¬ Defensible coordinate F 400 1 := by
  obtain ⟨F,hF,size,each,_,sub,_,full,_⟩ := example_family (k+2) (by omega)
  have ne : F.Nonempty := by
    by_contra! h
    rw [h,ncard_empty] at size
    omega
  refine ⟨F,hF,ne,fun f hf => (each f hf).1,?_,?_⟩
  · intro G hG hsmall
    have hne : G ≠ F := by intro h;subst G;omega
    exact sub G (ssubset_iff_subset_ne.mpr ⟨hG,hne⟩) 400 le_rfl
  rw [full 400 1 le_rfl]
  norm_num

end Many
end Landscape
