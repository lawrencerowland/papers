import Landscape.Segments
import Landscape.Openings

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map Route
open Detours.Descent (Account)
namespace Landscape.Many

variable {n : ℕ} {i j : Fin n} {x b d : ℝ}

theorem roof (V : Valley) {x : ℝ} (hx : x ∈ strip) :
    IsGreatest (columnValues (base V) x) (max ((base V) (x,-1)) ((base V) (x,1))) := by
  constructor
  · rcases le_total ((base V) (x,-1)) ((base V) (x,1)) with h|h
    · rw [max_eq_right h]; exact ⟨1,by norm_num [strip],rfl⟩
    · rw [max_eq_left h]; exact ⟨-1,by norm_num [strip],rfl⟩
  rintro _ ⟨y,hy,rfl⟩
  have he : 0 ≤ edge x := by
    by_cases hz : x = -2 ∨ x = 2
    · exact (edge_zero hz).ge
    exact (edge_pos ⟨lt_of_le_of_ne hx.1 (Ne.symm (not_or.mp hz).1),
      lt_of_le_of_ne hx.2 (not_or.mp hz).2⟩).le
  simp only [base]
  rcases le_total y (-1) with h|h
  · exact le_max_of_le_left (mul_le_mul_of_nonneg_left
      ((outer_up V hx).monotoneOn ⟨hy.1,h⟩ (by norm_num) h) he)
  rcases le_total y 0 with k|k
  · exact le_max_of_le_left (mul_le_mul_of_nonneg_left
      ((south_down V hx).antitoneOn (by norm_num) ⟨h,k⟩ h) he)
  rcases le_total y 1 with m|m
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_left
      ((north_up V hx).monotoneOn ⟨k,m⟩ (by norm_num) m) he)
  exact le_max_of_le_right (mul_le_mul_of_nonneg_left
    ((outer_down V hx).antitoneOn (by norm_num) ⟨m,hy.2⟩ m) he)

theorem same_sky (i j : Fin n) (hx : x ∈ strip) :
    sSup (columnValues (hill i) x) = sSup (columnValues (hill j) x) := by
  unfold hill
  rw [(roof (row i) hx).csSup_eq,(roof (row j) hx).csSup_eq]
  simp only [base,(rows (row i) x).2.1,(rows (row j) x).2.1,
    (rows (row i) x).2.2.2.1,(rows (row j) x).2.2.2.1]

theorem by_gate (j : Fin n) :
    ∃ T : Journey coordinate P Q 4, ∀ i : Fin n, i ≠ j → Account (hill i ∘ T.go) 0 4 400 := by
  obtain ⟨T,hT⟩ := via (x:=centre j) ⟨by linarith [(centre_mem j).1],(centre_mem j).2⟩
  refine ⟨T,fun i h => ?_⟩
  apply (hT (row i)).bigger
  change 800-(400-12*gap i (centre j)) ≤ 400
  rw [other_open h.symm];norm_num

theorem alone (hn : 2 ≤ n) (i : Fin n) : fitsR coordinate (hill i) 4 400 := by
  have hc : 1 < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ,Fintype.card_fin];omega
  obtain ⟨j,-,hj⟩ := Finset.exists_mem_ne hc i
  obtain ⟨T,hT⟩ := by_gate j
  exact ⟨T,hT i hj.symm⟩

theorem pass_value (hn : 2 ≤ n) (i : Fin n) : bestPass (hill i) = 400 :=
  Climb.pass_eq (valid (row i)) (entry_cost i) (to_coord (alone hn i))

theorem no_less (h : fitsR coordinate (hill i) d b) : 400 ≤ b := by
  obtain ⟨T,ht⟩ := h
  obtain ⟨s,hs,eq⟩ := visit T
  have k := cost_at (valid (row i)) ht hs
  rw [show T.go s = ((T.go s).1,0) from Prod.ext rfl eq] at k
  change 800 - hill i ((T.go s).1,0) ≤ b at k
  linarith [entry_cost i (T.go s).1]

theorem at_least_four {f : Plane → ℝ} (h : fitsR coordinate f d b) : 4 ≤ d := by
  have e := direct_distance h
  norm_num [Ruler.diag,coordinate] at e
  exact e

theorem menu (hn : 2 ≤ n) (i : Fin n) (b d : ℝ) :
    shortestR coordinate (hill i) b d ↔ 400 ≤ b ∧ d = 4 := by
  constructor
  · rintro ⟨h,hbest⟩
    have hb := no_less h
    exact ⟨hb,le_antisymm (hbest 4 (legible.bigger (alone hn i) hb)) (at_least_four h)⟩
  rintro ⟨hb,rfl⟩
  exact ⟨legible.bigger (alone hn i) hb,fun _ h => at_least_four h⟩

theorem proper {G : TerrainSet} (hG : G ⊂ family n) (hb : 400 ≤ b) :
    Shared coordinate G b 4 := by
  obtain ⟨_,⟨j,rfl⟩,outside⟩ := Set.exists_of_ssubset hG
  obtain ⟨T,hT⟩ := by_gate j
  refine ⟨T,fun f hf => ?_⟩
  obtain ⟨i,rfl⟩ := hG.1 hf
  exact (hT i (by rintro rfl; exact outside hf)).bigger hb

theorem through (hb : 412 ≤ b) : Shared coordinate (family n) b 4 := by
  obtain ⟨T,hT⟩ := via (x:=0) (by norm_num)
  refine ⟨T,?_⟩
  rintro _ ⟨i,rfl⟩
  exact (hT (row i)).bigger (by linarith [((row i).bounds 0).1])

theorem best_shared {G : TerrainSet} {r : ℝ} (h : Shared coordinate G b 4) (hr : 1 ≤ r) :
    Defensible coordinate G b r := by
  rw [split_choice]
  refine ⟨4,h,?_⟩
  rintro e ⟨f,_,he⟩
  have h4 := at_least_four he
  exact h4.trans (le_mul_of_one_le_left (by linarith) hr)

theorem threshold (hn : 2 ≤ n) (b : ℝ) {r : ℝ} (hr : 1 ≤ r) :
    Defensible coordinate (family n) b r ↔ 412 ≤ b := by
  constructor
  · rw [split_choice]
    exact fun ⟨_,h,_⟩ => no_walk hn h
  exact fun hb => best_shared (through hb) hr

end Landscape.Many
