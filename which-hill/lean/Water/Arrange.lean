import Water.Pivot

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Trade
open Paired Paired.Sard Paired.Layout
open Spiral Wrap

/-! The outer twist hides the whole configuration. The next rotation
lets us place all auxiliary sites off the two axes for any finite list
of viewing directions, including horizontal lines. The last quarter-turn
makes the crossing tile identical in orientation to every other tile. -/

def outer : Spiral.Ring := ⟨hub,1/10,3/20,by norm_num,by norm_num⟩
def middle : Spiral.Ring := ⟨hub,1/20,1/12,by norm_num,by norm_num⟩

theorem hub_eq : hub = axle (17/20) := rfl

theorem outer_fits : Fits outer :=
  fits_axle outer (h := 17/20) (by norm_num [rangeCentre]) hub_eq (by norm_num [outer])

theorem middle_fits : Fits middle :=
  fits_axle middle (h := 17/20) (by norm_num [rangeCentre]) hub_eq (by norm_num [middle])

namespace Board
variable (B : Board) {v z : ℂ}

def pivot : Spiral.Ring := ⟨axle B.b,B.r,B.η,B.r_pos,B.r_small⟩
theorem pivot_fits : Fits B.pivot :=
  fits_axle B.pivot (h := B.b)
    ⟨by linarith [B.b_range.1],by linarith [B.b_range.2]⟩ rfl
    (show B.η ≤ 7/20 by linarith [B.cap])

def azimuth (z : ℂ) := hub + cis B.θ * (z-hub)
def prepare (z : ℂ) := spin middle B.θ (outer.turn z)
def place (z : ℂ) := spin B.pivot (π/2) (B.prepare z)
def transform : Warp :=
  ((rotateDisk outer (-(4*π)) outer_fits).thenMap
    (rotateDisk middle B.θ middle_fits)).thenMap (rotateDisk B.pivot (π/2) B.pivot_fits)

theorem transform_apply (z : ℂ) : B.transform.map (xy z) = xy (B.place z) := by
  change (rotateDisk B.pivot (π/2) B.pivot_fits).map
    ((rotateDisk middle B.θ middle_fits).map
      ((rotateDisk outer (-(4*π)) outer_fits).map (xy z))) = _
  rw [rotate_apply,rotate_apply,rotate_apply,spin_turn]
  rfl

theorem azimuth_rad (z : ℂ) : ‖B.azimuth z-hub‖ = ‖z-hub‖ := by
  simp [azimuth]

theorem prepare_rad (z : ℂ) : ‖B.prepare z-hub‖ = ‖z-hub‖ :=
  (spin_rad middle B.θ _).trans (outer.turn_circ z)

theorem prepare_inner (hz : ‖z-hub‖ ≤ 1/20) : B.prepare z = B.azimuth z := by
  have h : ‖z-outer.c‖ ≤ outer.p := by
    change ‖z-hub‖ ≤ 1/10
    linarith
  rw [prepare,outer.inner h,spin_inner middle B.θ hz]
  rfl

theorem pivot_radius (z : ℂ) : ‖B.place z-axle B.b‖ = ‖B.prepare z-axle B.b‖ :=
  spin_rad B.pivot _ _

theorem pivot_far (hz : B.η ≤ ‖B.prepare z-axle B.b‖) : B.place z = B.prepare z :=
  spin_outer B.pivot _ hz

theorem pivot_far_of_room (hz : 1/20 ≤ ‖B.prepare z-hub‖) :
    B.place z = B.prepare z := by
  exact B.pivot_far (by change B.η ≤ ‖B.prepare z-hub‖;linarith [B.cap])

theorem rail_rotation (hz : 1/10 ≤ ‖z-hub‖) : B.place z = outer.turn z := by
  have h1 := outer.turn_circ z
  change ‖outer.turn z-hub‖ = ‖z-hub‖ at h1
  rw [B.pivot_far_of_room (by rw [prepare_rad]; linarith : 1/20 ≤ ‖B.prepare z-hub‖)]
  exact spin_outer middle _ (by change 1/12 ≤ ‖outer.turn z-hub‖;linarith)

theorem other_room (hv : v ∈ B.A) (hn : v ≠ 0) (hp : B.patch v z) :
    B.η ≤ ‖z-axle B.b‖ := by
  have he := B.pocket_y hv hn (B.in_pocket hp)
  have hi := (abs_coordinate z B.b).2
  linarith [he.1,B.pos]

theorem original_patch (hv : v ∈ B.A) :
    B.patch v (B.place z) ↔ B.patch v (B.prepare z) := by
  by_cases hn : v = 0
  · rw [hn,patch,patch,site_zero,pivot_radius]
  constructor
  · intro h
    have hu := B.other_room hv hn h
    rw [pivot_radius] at hu
    rwa [B.pivot_far hu] at h
  intro h
  rwa [B.pivot_far (B.other_room hv hn h)]

theorem final_patch (hv : v ∈ B.A) :
    B.patch v (B.place z) ↔ B.patch v (B.azimuth z) := by
  rw [B.original_patch hv]
  by_cases h : ‖z-hub‖ ≤ 1/20
  · rw [B.prepare_inner h]
  apply iff_of_false
  · intro hp
    have he := B.patch_close hv hp
    rw [B.prepare_rad] at he
    linarith
  intro hp
  have he := B.patch_close hv hp
  rw [B.azimuth_rad] at he
  linarith

theorem place_at_origin (h : B.patch 0 (B.azimuth z)) :
    B.place z - B.site 0 = Complex.I*(B.azimuth z - B.site 0) := by
  have hl := B.patch_close B.zero h
  rw [azimuth_rad] at hl
  have he : ‖B.azimuth z-axle B.b‖ < B.r := by simpa [patch] using h
  rw [place,B.prepare_inner (by linarith : ‖z-hub‖ ≤ 1/20),
    spin_inner B.pivot _ he.le,cis_quarter,B.site_zero]
  change axle B.b + _ - _ = _
  rw [add_sub_cancel_left]
  rfl

theorem place_else (hv : v ∈ B.A) (hn : v ≠ 0) (h : B.patch v (B.azimuth z)) :
    B.place z = B.azimuth z := by
  have hl := B.patch_close hv h
  rw [azimuth_rad] at hl
  have hu := B.prepare_inner (by linarith : ‖z-hub‖ ≤ 1/20)
  have he : B.η ≤ ‖B.prepare z-axle B.b‖ := by rw [hu];exact B.other_room hv hn h
  exact (B.pivot_far he).trans hu

theorem actual_inside (hv : v ∈ B.A) (h : B.patch v (B.azimuth z)) :
    xy z ∈ Paired.Sard.inner := by
  have hl := B.patch_close hv h
  rw [azimuth_rad] at hl
  apply outer_fits.fits
  change ‖z-hub‖ ≤ 3/20
  linarith

end Board
end Water.Trade
