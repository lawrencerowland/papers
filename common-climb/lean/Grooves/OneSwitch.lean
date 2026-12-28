import Grooves.Divide
import Grooves.Crossing
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

open Route
namespace Splice
variable {d r t L s b : ℝ} {p q v : Plane} {f g : Plane → ℝ}

theorem saves.reduce {T : Journey euclidean p q d} {s' : ℝ}
    (hT : saves T f L s) (hle : s' ≤ s) : saves T f L s' :=
  Account.bigger hT (by linarith)

/-- A prefix of the first walk, one connecting leg and the suffix of the second.
    The two original walks are cut at the same time. -/
def via (T U : Journey euclidean P Q d) {t : ℝ} (ht : t ∈ Icc 0 d)
    (r : ℝ) (F : TerrainSet) (b : ℝ) : Prop :=
  ∃ W : Journey euclidean (T.go t) (U.go t) r,
    ∀ u ∈ F, climbsAtMost u (((head T ht).join W).join (tail U ht)) b

theorem via.pack {T U : Journey euclidean P Q d} {ht : t ∈ Icc 0 d} {F : TerrainSet}
    (h : via T U ht r F b) : OneWalk euclidean F b (d+r) := by
  obtain ⟨W,hW⟩ := h
  have hw : OneWalk euclidean F b (t+r+(d-t)) :=
    ⟨((head T ht).join W).join (tail U ht),hW⟩
  rwa [show t+r+(d-t) = d+r by ring] at hw

theorem transfer (T U : Journey euclidean P Q d) {t : ℝ} (ht : t ∈ Icc 0 d)
    (hr : euclidean.step (T.go t) (U.go t) ≤ r)
    (hf : Admissible f) (hg : Admissible g) (hc : SlopeCap f L) (hk : SlopeCap g L)
    (hT : saves (head T ht) f L s) (hU : saves (tail U ht) g L s) :
    via T U ht r {f,g} (L*(d+r)/2-s) := by
  obtain ⟨W⟩ := chord (T.inside _) (U.inside _) hr
  let Y := ((head T ht).join W).join (tail U ht)
  have h1 : saves Y f L (s+0+0) :=
    (hT.add (free_leg W hc)).add (free_leg (tail U ht) hc)
  have h2 : saves Y g L (0+0+s) :=
    ((free_leg (head T ht) hk).add (free_leg W hk)).add hU
  refine ⟨W,?_⟩
  rintro u (hu|hu)
  · subst u
    apply (Landscape.ascent_iff hf Y).mp
    exact Account.bigger h1 (by linarith [show f P = f Q from hf.left.trans hf.right.symm])
  rw [mem_singleton_iff.mp hu]
  apply (Landscape.ascent_iff hg Y).mp
  exact Account.bigger h2 (by linarith [show g P = g Q from hg.left.trans hg.right.symm])

/-- Two short individual walks give one shared walk by a single switch. -/
theorem switch_witness (T U : Journey euclidean P Q d)
    (hf : Admissible f) (hg : Admissible g)
    (hc : SlopeCap f L) (hk : SlopeCap g L)
    (hT : Account (f ∘ T.go) 0 d b) (hU : Account (g ∘ U.go) 0 d b) :
    ∃ t : ℝ, ∃ ht : t ∈ Icc 0 d,
      via T U ht (√(d^2-8)) {f,g} (b/2+L*d/4+L*√(d^2-8)/2) ∨
      via U T ht (√(d^2-8)) {f,g} (b/2+L*d/4+L*√(d^2-8)/2) := by
  let s := L*d/4-b/2
  have hn : b/2+L*d/4+L*√(d^2-8)/2 = L*(d+√(d^2-8))/2-s := by unfold s;ring
  rw [hn]
  rcases le_total 0 s with hp|hp
  · obtain ⟨t,ht,h|h⟩ := either_order T U hf hg hc hk hT hU
      (show 2*s ≤ L*d/2-b by unfold s;linarith) hp
    · refine ⟨t,ht,Or.inl ?_⟩
      exact transfer T U ht (separation T U ht) hf hg hc hk h.1 h.2
    refine ⟨t,ht,Or.inr ?_⟩
    rw [Set.pair_comm]
    exact transfer U T ht (separation U T ht) hg hf hk hc h.1 h.2
  have ht : (0:ℝ) ∈ Icc 0 d := ⟨le_rfl,T.nonneg⟩
  refine ⟨0,ht,Or.inl ?_⟩
  exact transfer T U ht (separation T U ht) hf hg hc hk
    ((free_leg _ hc).reduce hp) ((free_leg _ hk).reduce hp)

theorem one_switch (hf : Admissible f) (hg : Admissible g)
    (hc : SlopeCap f L) (hk : SlopeCap g L)
    (h1 : fitsR euclidean f d b) (h2 : fitsR euclidean g d b) :
    OneWalk euclidean {f,g} (b/2+L*d/4+L*√(d^2-8)/2) (d+√(d^2-8)) := by
  obtain ⟨T,hT⟩ := h1
  obtain ⟨U,hU⟩ := h2
  obtain ⟨_,_,h|h⟩ := switch_witness T U hf hg hc hk hT hU
  · exact h.pack
  exact h.pack

theorem switch_bound (hm : Matched f g) (hc : SlopeCap f L) (hk : SlopeCap g L)
    (h : fitsR euclidean f d b) (N : Ruler) :
    price N f g ≤ b/2+L*d/4+L*√(d^2-8)/2 := by
  rw [ruler_independent N euclidean]
  exact csInf_le (bounded_below _ _ _) ⟨_,one_switch hm.2.1 hm.2.2.1 hc hk h
    ((hm.2.2.2.2.2.2.2.2.2.1 _ _ _).mp h)⟩

/-- A strict saving over the general ceiling as the distance allowance vanishes. -/
theorem near_diagonal {F G : ℕ → Plane → ℝ} {D : ℕ → ℝ} (hL : 800 < L)
    (hD : Tendsto D atTop (𝓝 (euclidean.step P Q)))
    (hs : ∀ n, Matched (F n) (G n) ∧ SlopeCap (F n) L ∧ SlopeCap (G n) L ∧
      fitsR euclidean (F n) (D n) 400) :
    200+L*√2/2 < L ∧ ∀ y : ℝ, 200+L*√2/2 < y →
      ∀ᶠ n in atTop, ∀ N : Ruler, price N (F n) (G n) < y := by
  have hq : √(2:ℝ) < 3/2 := by nlinarith [root_square]
  refine ⟨by linarith [mul_lt_mul_of_pos_left hq (by linarith : 0 < L)],?_⟩
  let V := fun d : ℝ => 400/2+L*d/4+L*√(d^2-8)/2
  have hV : Continuous V := by unfold V;fun_prop
  have hv : V (euclidean.step P Q) = 200+L*√2/2 := by
    unfold V
    rw [base_distance,eDiag,mul_pow,root_square,show (2:ℝ)^2*2-8=0 by norm_num,Real.sqrt_zero]
    ring
  intro y hy
  have ht : Tendsto (V ∘ D) atTop (𝓝 (V (euclidean.step P Q))) :=
    (hV.tendsto _).comp hD
  rw [hv] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hy)] with n hn
  obtain ⟨hm,hf,hg,hb⟩ := hs n
  exact fun N => lt_of_le_of_lt (switch_bound hm hf hg hb N) hn

theorem metre (hm : Matched f g) (hc : SlopeCap f 1000) (hk : SlopeCap g 1000)
    (h : fitsR euclidean f (euclidean.step P Q+1/1000) 400) (N : Ruler) :
    price N f g < 945 := by
  apply lt_of_le_of_lt (switch_bound hm hc hk h N)
  rw [base_distance,eDiag]
  have hq : √(2:ℝ) < 1.414214 := by nlinarith [root_square]
  have hr : √((2*√(2:ℝ)+1/1000)^2-8) < 0.07522 := by
    apply (Real.sqrt_lt' (by norm_num : (0:ℝ) < 0.07522)).mpr
    nlinarith [root_square]
  linarith

end Splice

end Sharp
end Grooves
