import Water.Stagger

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}

variable {i j h w M : ℝ}

/-- Three pairs of fixed sites suffice to identify the dial on the
whole interval, even for a frame that allows no crossing. The choice
of sites uses just the position of the supplied discrepancy. -/
theorem six_spots (p : Plane) (hp : 0 < p.1) :
    ∃ A : Finset Plane, A.card ≤ 6 ∧ (∀ q ∈ A, q ∈ frame ∧ q.1 ∈ Ioo 0 (p.1/2)) ∧
      ∃ readDial : ((q : Plane) → q ∈ A → ℝ) → ℝ, ∀ t : ℝ,
        film t p ≠ reference p → readDial (fun q _ => film t q) = Compass.index t := by
  have hr := half_pos hp
  obtain ⟨k,hk,d,hg⟩ := choose_strip (max 128 (p.1/2)⁻¹+1)
  have hg' := hg.sites_ok hr hk
  have hs := sites_card k d
  have hw : panel (sites k d) (p.1/2) :=
    ⟨hs.trans (by norm_num),hg',fun _ hu _ hv => sites_identify hg hu hv⟩
  refine ⟨_,hs,hg',fun y => lookup (sites k d) (fun q => y q.val q.property),?_⟩
  intro t ht
  exact ready hw hr (changed ht).2.le

end Water.Track
