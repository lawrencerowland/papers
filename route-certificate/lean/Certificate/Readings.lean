import Certificate.Necessary

noncomputable section
open Set Metric Filter Topology Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account Can)
open Water.Wrap Water.Spiral Water.Trade
namespace Route.Gate.Sample

variable {ε δ x y u s t a b c d : ℝ} {N : Ruler} {n : ℕ}


local notation "S" => Real.smoothTransition

/-- In the unwrapped coordinates the change vanishes south of the
original sill and beyond a narrow strip just to its north. -/
def away (n : ℕ) (a : ℝ) (p : Plane) := crossY n p ≤ 0 ∨ 2*a < crossY n p

theorem avoid_finite (n : ℕ) {A : Set Plane} (ha : A.Finite) :
    ∃ a ∈ Ioo (0:ℝ) 0.05, ∀ p ∈ A, away n a p := by
  induction A,ha using Set.Finite.induction_on with
  | empty => exact ⟨0.01,by norm_num,fun p hp => (Set.notMem_empty p hp).elim⟩
  | @insert p A _ _ ih =>
    obtain ⟨a,ht,hA⟩ := ih
    rcases le_or_gt (crossY n p) 0 with h|h
    · refine ⟨a,ht,?_⟩
      rintro x (rfl|hx)
      · exact Or.inl h
      exact hA _ hx
    let b := min a (crossY n p/4)
    have hb : b ≤ a := min_le_left _ _
    refine ⟨b,⟨lt_min ht.1 (by positivity),hb.trans_lt ht.2⟩,?_⟩
    rintro x (rfl|hx)
    · exact Or.inr (by unfold b;linarith [min_le_right a (crossY n x/4)])
    exact (hA x hx).imp_right (fun h => by linarith)

theorem agree_open (h : Small a δ ε) {p : Plane}
    (hy : crossY n p < 0 ∨ 2*a < crossY n p) :
    mapHill n a δ ε =ᶠ[𝓝 p] terrain n 0 := by
  have hh : hill a δ ε =ᶠ[𝓝 ((wind n).map p)] base 0 :=
    original_near h ((wind n).map p).1 hy
  exact hh.comp_tendsto (wind n).map.continuous.continuousAt

theorem agree (h : Small a δ ε) {p : Plane} (hy : away n a p) :
    mapHill n a δ ε p = terrain n 0 p := by
  rcases hy with e|e
  · change edge _ * altered a δ ε _ _ = edge _ * column 0 _ _
    unfold crossY at e
    rw [below h _ e]
  exact (agree_open h (Or.inr e)).eq_of_nhds

/-- Even at points on the old sill, equality of the derivatives follows
from equality on the open lower side by continuity. -/
theorem same_jet (h : Small a δ ε) {p : Plane} (hy : away n a p) (j : ℕ) :
    iteratedFDeriv ℝ j (mapHill n a δ ε) p = iteratedFDeriv ℝ j (terrain n 0) p := by
  have easy (q : Plane) (hq : crossY n q < 0 ∨ 2*a < crossY n q) :
      iteratedFDeriv ℝ j (mapHill n a δ ε) q = iteratedFDeriv ℝ j (terrain n 0) q :=
    ((agree_open h hq).iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds
  rcases hy with hq|hq
  · rcases hq.eq_or_lt with hq|hq
    · let v (t : ℝ) := (wind n).map.symm (((wind n).map p).1,t)
      have hv : Continuous v := (wind n).map.symm.continuous.comp
        (continuous_const.prodMk continuous_id)
      have hv₀ : v 0 = p := by
        unfold v
        rw [show (((wind n).map p).1,0) = (wind n).map p from Prod.ext rfl hq.symm,
          (wind n).map.symm_apply_apply]
      have eq : EqOn ((iteratedFDeriv ℝ j (mapHill n a δ ε)) ∘ v)
          ((iteratedFDeriv ℝ j (terrain n 0)) ∘ v) (Iio (0:ℝ)) := by
        intro t ht
        apply easy
        left
        simpa only [crossY,v,(wind n).map.apply_symm_apply] using (show t < 0 from ht)
      have hj : (j : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
      have hm := eq.closure
        (((map_properties h n).1.smooth.continuous_iteratedFDeriv hj).comp hv)
        (((smooth_terrain n (by norm_num : (0:ℝ) ∈ Icc 0 1)).smooth.continuous_iteratedFDeriv hj).comp hv)
      have he := hm (show (0:ℝ) ∈ closure (Iio 0) by rw [closure_Iio,mem_Iic])
      rwa [Function.comp_apply,Function.comp_apply,hv₀] at he
    exact easy _ (Or.inl hq)
  exact easy _ (Or.inr hq)

end Route.Gate.Sample
