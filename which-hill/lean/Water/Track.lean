import Water.Grade

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Trade
open Paired Paired.Sard Paired.Layout
open Spiral Wrap

namespace Grade
variable {B : Board} (G : Grade B) (k : Bool)

def alongPath (y : ℝ) := G.φ (B.level k y)

theorem forced {X Y : ℝ → ℝ} (hw : Walk X Y) :
    ∃ t ∈ times, G.mountain k (X t,Y t) ≤ G.floorLine k := by
  have h := B.transform.walk hw
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show (-1:ℝ) ≤ 1 by norm_num) h.2.1
    (show B.b ∈ Icc (B.transform.map (X (-1),Y (-1))).2 (B.transform.map (X 1,Y 1)).2 by
      rw [hw.2.2.1,hw.2.2.2.1,hw.2.2.2.2.1,hw.2.2.2.2.2.1,B.transform.left,B.transform.right]
      exact ⟨by change -1 ≤ B.b;linarith [B.b_range.1],B.b_range.2.le⟩)
  refine ⟨t,ht,G.inc.monotone ?_⟩
  change B.land k ((B.transform.map (X t,Y t)).1,(B.transform.map (X t,Y t)).2) ≤ _
  dsimp only at he
  rw [he]
  exact B.barrier k _

theorem hike :
    ∃ X Y, Walk X Y ∧ ∀ t ∈ times, G.mountain k (X t,Y t) = G.alongPath k t := by
  have h : Walk B.route id := by
    refine ⟨B.route_smooth.continuous.continuousOn,continuousOn_id,B.crown_near.2,rfl,
      B.crown_far.2,rfl,?_⟩
    intro t ht
    have hh := abs_le.mp (B.route_bound t)
    refine ⟨⟨by linarith [hh.1],by linarith [hh.2]⟩,?_⟩
    change t ∈ strip
    constructor <;> linarith [ht.1,ht.2]
  refine ⟨_,_,B.transform.flip.walk h,?_⟩
  intro t _
  change G.φ (B.land k (B.transform.map (B.transform.map.symm (B.route t,t)))) = _
  rw [B.transform.map.apply_symm_apply,B.crest_eq k t];rfl

@[simp] theorem along_b : G.alongPath k B.b = G.floorLine k := by
  simp [alongPath,floorLine]

theorem along_first : G.alongPath k (-1) = 800 := by
  have hh := B.crest_eq k (-1)
  rw [B.crown_near.2,(B.land_ok k).left] at hh
  rw [alongPath,← hh,G.summit]

theorem along_min {y : ℝ} (h : y ∈ times) :
    G.alongPath k B.b ≤ G.alongPath k y := by
  apply G.inc.monotone
  rcases le_total y B.b with h'|h'
  · exact (B.level_down k).antitoneOn ⟨h.1,h'⟩ ⟨h.1.trans h',le_rfl⟩ h'
  exact (B.level_up k).monotoneOn ⟨le_rfl,B.b_range.2.le⟩ ⟨h',h.2⟩ h'

theorem pass : bestPass (G.mountain k) = G.floorLine k := by
  apply greatest_pass
  intro r
  constructor
  · rintro ⟨X,Y,hw,h⟩
    obtain ⟨t,ht,hb⟩ := G.forced k hw
    exact (h t ht).trans hb
  intro hh
  obtain ⟨X,Y,hw,h⟩ := G.hike k
  refine ⟨X,Y,hw,fun t ht => hh.trans ?_⟩
  rw [h t ht,← G.along_b k]
  exact G.along_min k ht

theorem descent_step {s t : ℝ} (hs : s ∈ times) (ht : t ∈ times) (hst : s ≤ t) :
    max (G.alongPath k s - G.alongPath k t) 0 ≤
      G.alongPath k (min s B.b) - G.alongPath k (min t B.b) := by
  rcases le_total t B.b with h|h
  · rw [min_eq_left h,min_eq_left (hst.trans h)]
    exact max_le le_rfl (sub_nonneg.mpr (G.inc.monotone
      ((B.level_down k).antitoneOn ⟨hs.1,hst.trans h⟩ ⟨ht.1,h⟩ hst)))
  rw [min_eq_right h]
  rcases le_total s B.b with h'|h'
  · rw [min_eq_left h']
    exact max_le (sub_le_sub_left (G.along_min k ht) _) (sub_nonneg.mpr (G.along_min k hs))
  rw [min_eq_right h',sub_self]
  exact max_le (sub_nonpos.mpr (G.inc.monotone
    ((B.level_up k).monotoneOn ⟨h',hs.2⟩ ⟨h,ht.2⟩ hst))) le_rfl

theorem descent : Budgets (G.mountain k) (G.floorLine k) := by
  intro L
  constructor
  · rintro ⟨X,Y,hw,h⟩
    obtain ⟨t,ht,hb⟩ := G.forced k hw
    have hu := includes_drop h ht
    rw [hw.2.2.1,hw.2.2.2.1,(G.mountain_ok k).left] at hu
    linarith
  intro h
  obtain ⟨X,Y,hw,he⟩ := G.hike k
  refine ⟨X,Y,hw,?_⟩
  intro n τ hm ha hb
  let F := fun i => G.alongPath k (min (τ i) B.b)
  have hr (i : ℕ) (hi : i ≤ n) : τ i ∈ times :=
    ⟨ha ▸ hm (Nat.zero_le i),hb ▸ hm hi⟩
  refine le_trans (b := ∑ i ∈ Finset.range n, (F i - F (i+1))) ?_ ?_
  · apply Finset.sum_le_sum
    intro i hi
    have ht := Finset.mem_range.mp hi
    dsimp only
    rw [he _ (hr i ht.le),he _ (hr (i+1) ht)]
    exact G.descent_step k (hr i ht.le) (hr (i+1) ht) (hm (Nat.le_succ i))
  rw [Finset.sum_range_sub']
  unfold F
  rw [ha,hb,min_eq_left (by linarith [B.b_range.1] : -1 ≤ B.b),
    min_eq_right B.b_range.2.le,G.along_first,G.along_b]
  exact h

end Grade
end Water.Trade
