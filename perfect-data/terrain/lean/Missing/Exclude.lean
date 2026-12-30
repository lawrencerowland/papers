import Missing.Pass
import Missing.Limit

/-! Read exclusion information off one fixed terrain, then apply it to
every possible terrain of the same law. -/

noncomputable section
open Filter MeasureTheory Set Topology Real Paired
open scoped ContDiff

namespace Missing

open Paired.Sard Paired.Layout Metric
variable {E : Set ℝ} {x y u v : ℝ}

theorem Plan.value_range (P : Plan E) (hv : P.metres v ∈ E) :
    v ∈ Icc (0:ℝ) 1 := by
  have h₁ : P.m ≤ P.m+(P.M-P.m)*v := P.first.2 hv
  have h₂ : P.m+(P.M-P.m)*v ≤ P.M := P.last.2 hv
  have hh := sub_pos.mpr P.gap
  exact ⟨le_of_mul_le_mul_left (by linarith) hh,le_of_mul_le_mul_left (by linarith) hh⟩

namespace Cut
variable {E : Set ℝ} {P : Plan E} (W : Cut P) {p : Plane} {x y u v : ℝ}

def pit := P.farInv (0,W.centre)

theorem pit_y : W.pit.2 = 0 := zero_div _
theorem pit_coord : P.farXY W.pit = (0,W.centre) := P.far_inverse _
theorem pit_mem : W.pit ∈ remote := by
  apply P.far_zone
  rw [W.pit_coord]
  have ho := W.order
  exact ⟨by simp only [zero_pow (by decide : 2 ≠ 0)]; linarith [P.big],
    abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem pit_local :
    ∃ R > 0, ∀ q ∈ ball W.pit R, P.m + ((P.M-P.m)*P.D₀^2)*(q.2-W.pit.2)^2 ≤ W.hill q := by
  let F := fun q : Plane => (P.D₀*q.2)^2 + W.T (P.farXY q).2
  have hc : Continuous F := (continuous_const.mul continuous_snd |>.pow 2).add
    (W.T_smooth.continuous.comp P.far_smooth.continuous.snd)
  have he : F W.pit = 0 := by
    unfold F
    simp [W.pit_coord,W.pit_y,W.T_centre]
  have hv : (P.farXY W.pit).2 ∈ Ioo W.joint (3/2) := by
    rw [W.pit_coord]
    exact ⟨W.order.2.2.1,W.order.2.2.2.1⟩
  apply Metric.mem_nhds_iff.mp
  filter_upwards [remote_open.mem_nhds W.pit_mem,
    P.far_smooth.continuous.snd.continuousAt (isOpen_Ioo.mem_nhds hv),
    hc.continuousAt (ge_mem_nhds (by rw [he]; norm_num : F W.pit < 1))]
    with q hq hv' hq'
  have ht := W.hollow (w := (P.farXY q).2) (Ioo_subset_Icc_self hv')
  change F q ≤ 1 at hq'
  have hm : F q ∈ Icc (0:ℝ) 1 := ⟨add_nonneg (sq_nonneg _) ht,hq'⟩
  have hl : (P.D₀*q.2)^2 ≤ 1 := (le_add_of_nonneg_right ht).trans hq'
  change P.m + ((P.M-P.m)*P.D₀^2)*(q.2-W.pit.2)^2 ≤ W.hill q
  rw [W.second_core hq hl, W.pit_y,sub_zero]
  change _ ≤ P.Φ (F q)
  rw [P.Φ_core hm,Source.metres]
  unfold F
  linarith only [mul_nonneg (sub_pos.mpr P.gap).le ht]

theorem critical_heights (hi : p ∈ Sard.inner) (hd : fderiv ℝ W.hill p = 0)
    (hpeak : W.hill p < 800) : W.hill p ∈ E ∧ (W.hill p = P.m → p = W.pit) := by
  by_cases hc : p ∈ central
  · obtain ⟨hu,hv,_⟩ := W.central_critical hc hd
    obtain ⟨hE,hpos⟩ := W.R_critical hv
    have he : W.hill p = P.Φ (W.R (P.nearXY p).2) := by
      rw [W.central_eq hc,hu,W.firstPatch.core P (by norm_num : (0:ℝ)^2 ≤ 1),
        zero_pow (by decide : 2 ≠ 0),zero_add]
      rfl
    rw [he]
    exact ⟨by rwa [P.Φ_core (P.value_range hE)],fun h =>
      ((P.Φ_strict hpos).ne (P.Φ_zero.trans h.symm)).elim⟩
  by_cases hr : p ∈ remote
  · obtain ⟨hu,hv,_⟩ := W.remote_critical hr hd
    obtain ⟨hE,he⟩ := W.T_critical hv
    have ht : W.hill p = P.Φ (W.T (P.farXY p).2) := by
      rw [W.remote_eq hr,hu,W.secondPatch.core P (by norm_num : (0:ℝ)^2 ≤ 1),
        zero_pow (by decide : 2 ≠ 0),zero_add]
      rfl
    rw [ht]
    refine ⟨by rwa [P.Φ_core (P.value_range hE)],?_⟩
    intro hz
    have h' : P.farXY p = (0,W.centre) :=
      Prod.ext hu (he (P.Φ_strict.injective (hz.trans P.Φ_zero.symm)))
    exact (P.inverse_far p).symm.trans (congrArg P.farInv h')
  rcases P.fixed_critical hi hc ((W.outside hc hr).fderiv_eq.symm.trans hd) with rfl|rfl
  · exact (hpeak.ne W.left_peak.1).elim
  exact (hpeak.ne W.right_peak.1).elim

theorem sparse : sparseAt (Measure.map W.hill ground) P.m := by
  obtain ⟨R,hR,hb⟩ := W.pit_local
  refine hollow_sparse W.admissible ?_ hR
    (mul_pos (sub_pos.mpr P.gap) (sq_pos_of_pos P.Dpos)) hb
  intro q hq he hd
  have hi : q ∈ Sard.inner := by_contra
    (fun hn => P.hm.ne' (he.symm.trans (W.rim hq hn)))
  exact (W.critical_heights hi hd (by linarith [P.gap,P.hM])).2 he

theorem omitted : P.m ∉ choices (Measure.map W.hill ground) :=
  excluded W.sparse.1 W.sparse.2

theorem upper_inclusion : choices (Measure.map W.hill ground) ⊆ E \ {P.m} := by
  intro s hs
  obtain ⟨q,hq,hv,hd⟩ := reference_critical W.admissible hs
  have hb := (choices_inside _ hs).2
  exact ⟨hv ▸ (W.critical_heights hq hd (hv.trans_lt hb)).1,fun hm =>
    W.omitted ((show s = P.m from hm) ▸ hs)⟩

end Cut

end Missing
