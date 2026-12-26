import Detours.BankSplice
import Detours.BankRate

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Bank


open Waves Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

open Collection Waves.Route Fieldwork

variable {N : Plan} {k m : ℕ} {p : Plane} {ε : ℝ}

def ref (N : Plan) := mapHill N still
def sample (N : Plan) (k : ℕ) := mapHill N (slide (4*k))

theorem line_fixed (ha : Slow (frequency N)) (x : ℝ) :
    ∀ᶠ k in atTop, readLine (sample N k) x = readLine (ref N) x := by
  rcases le_or_gt x 0 with hx|hx
  · apply Eventually.of_forall
    intro k
    have he := left_same N (moving_slider (4*k)) fixed_slider
    exact funext fun y => Prod.ext (he (x,y) hx)
      (funext fun j => left_join (ok_hill ha (moving_slider (4*k))).smooth
        (ok_hill ha fixed_slider).smooth (fun p h => he p h.le) hx j)
  filter_upwards [eventually_gt_atTop 0,edge_limit.eventually (eventually_lt_nhds hx)] with k hk hv
  exact funext fun y => Prod.ext (outer_half N hk (x,y) hv)
    (funext fun j => right_join (outer_half N hk) hv j)

theorem near_derivatives (ha : Slow (frequency N)) (m : ℕ) (he : 0 < ε) :
    ∀ᶠ k in atTop, closeThrough m ε (sample N k) (ref N) := by
  have h := (ok_hill ha (moving_slider 0)).smooth
  obtain ⟨a,ha',hu⟩ := thin_strip h (ok_hill ha fixed_slider).smooth
    (fun p h => left_same _ (moving_slider 0) fixed_slider p h.le) he m
  filter_upwards [eventually_gt_atTop 0,
    edge_limit.eventually (eventually_lt_nhds ha')] with k hk hv
  intro j hj p hp
  unfold sample ref
  rcases le_or_gt p.1 (edge k) with hx|hx
  · rw [left_join (ok_hill ha (moving_slider (4*k))).smooth h (inner_half N hk) hx j]
    exact hu _ hj _ hp (hx.trans hv.le)
  rw [right_join (outer_half N hk) hx j,sub_self,norm_zero]
  exact he

theorem near_heights (N : Plan) (he : 0 < ε) :
    ∀ᶠ k in atTop, Local ε (sample N k) (ref N) := by
  have h2 : Continuous level := by unfold level foot extra;fun_prop
  have hu : ∀ᶠ x : ℝ in 𝓝 0, x < ε ∧ level x < 400+ε/2 := by
    refine (eventually_lt_nhds he).and ?_
    exact h2.continuousAt.eventually_lt continuousAt_const (by rw [pass_row];linarith)
  obtain ⟨r,hr,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_nhdsWithin_of_eventually_nhds (s := Ioi 0) hu)
  filter_upwards [eventually_gt_atTop 0,
    edge_limit.eventually (eventually_lt_nhds hr)] with k hk hv
  intro p hp
  have hpos : 0 < p.1 := lt_of_not_ge (fun h => hp (left_same _ (moving_slider _) fixed_slider _ h))
  have ht : p.1 ≤ edge k := le_of_not_gt (fun h => hp (outer_half N hk _ h))
  obtain ⟨hl,hn⟩ := hh (show p.1 ∈ Ioo (0:ℝ) r from ⟨hpos,ht.trans_lt hv⟩)
  rcases matched N (moving_slider (4*k)) fixed_slider p.1 p.2 with h|h
  · exact (hp h.1).elim
  have hne : plain N (slide (4*k)) (p.2,p.1) ≠ plain N still (p.2,p.1) :=
    fun hz => hp (h.1.trans (hz.trans h.2.symm))
  obtain ⟨hy,hb,hx⟩ := if_changed (moving_slider (4*k)) fixed_slider hne
  have hf (L : ℝ → ℝ) : |plain N L (p.2,p.1)-400| < ε/2 := by
    have hi := plain_max N L p.2 (show p.1 ∈ strip from ⟨by linarith [hy.1],by linarith [hy.2]⟩)
    rw [abs_lt]
    constructor <;> linarith [above L hy hb hx]
  refine ⟨⟨hpos,hl⟩,?_,?_⟩
  · change |mapHill N (slide (4*k)) (p.1,p.2)-400| < ε/2
    rw [h.1];exact hf _
  change |mapHill N still (p.1,p.2)-400| < ε/2
  rw [h.2];exact hf _

end Bank
end Detours
