import Water.Track

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Trade
open Paired Paired.Sard Paired.Layout
open Spiral Wrap

namespace Grade
variable {B : Board} (G : Grade B) (k : Bool)

def face (z : ℂ) := G.mountain k (xy z)

theorem face_eq (z : ℂ) : G.face k z = G.φ (B.land k (xy (B.place z))) := by
  simp only [face,mountain,Function.comp_apply,B.transform_apply]

variable {v w z : ℂ}

/-- Every tile has the same function of physical coordinates, even the
one through which every high crossing must pass. -/
theorem face_tile (hv : v ∈ B.A) (h : B.patch v (B.azimuth z)) :
    G.face k z = G.φ (200+((B.azimuth z-B.site v).re)^2 +
      B.drop (B.colour v == k) (‖B.azimuth z-B.site v‖^2)) := by
  have hp := B.final_patch hv |>.mpr h
  rw [G.face_eq,B.land_patch k hv hp]
  by_cases hn : v = 0
  · subst v
    rw [B.bed_start hp,B.place_at_origin h, norm_mul,Complex.norm_I,one_mul]
    have hu := congrArg Complex.im (B.place_at_origin h)
    rw [Complex.sub_im,B.site_im,B.row_zero,Complex.I_mul_im] at hu
    rw [hu]
  rw [B.bed_later (B.mem_cuts.mpr ⟨hn,hv⟩) hp,B.place_else hv hn h,
    Complex.sub_re,B.site_re]

theorem matching (hv : v ∈ B.A) (hw : w ∈ B.A) (hc : B.colour w = !B.colour v)
    {z' : ℂ} (he : B.azimuth z'-B.site w = B.azimuth z-B.site v)
    (h : B.patch v (B.azimuth z)) : G.face false z = G.face true z' := by
  have hp : B.patch w (B.azimuth z') := by rw [Board.patch,he];exact h
  rw [G.face_tile false hv h,G.face_tile true hw hp,hc,he]
  cases B.colour v <;> rfl

theorem common (h : ∀ v ∈ B.A, ¬ B.patch v (B.azimuth z)) :
    G.face false z = G.face true z := by
  have hp : ∀ v ∈ B.A, ¬ B.patch v (B.place z) :=
    fun _ hv ht => h _ hv ((B.final_patch hv).mp ht)
  rw [G.face_eq,G.face_eq,B.land_off false hp,B.land_off true hp]

theorem remote (h : 1/40 ≤ ‖z-hub‖) : G.face false z = G.face true z := by
  apply G.common
  intro v hv hp
  have hi := B.patch_close hv hp
  rw [B.azimuth_rad] at hi
  exact hi.not_ge h

theorem face_low (hv : v ∈ B.A) (h : B.patch v (B.azimuth z)) :
    G.face k z ≤ G.φ (201+B.δ) :=
  (G.face_eq k z).trans_le (G.inc.monotone (B.land_low k hv ((B.final_patch hv).mpr h)))

theorem face_pos (z : ℂ) (h : z ∈ box) : 0 ≤ G.face k z := by
  by_cases he : xy z ∈ Paired.Sard.inner
  · exact ((G.mountain_ok k).pos _ he).le
  exact ((G.mountain_ok k).rim _ h he).ge

theorem face_high (hz : ‖z-outer.c‖ ∈ Ioo outer.p outer.q)
    (he : outer.turn z = outer.c + (‖z-outer.c‖:ℂ) * Complex.I) :
    G.φ 400 ≤ G.face k z := by
  rw [G.face_eq,B.rail_rotation hz.1.le,he]
  apply G.inc.monotone
  apply le_trans _ (B.land_above k _)
  change 400 ≤ B.bed (xy (axle (17/20) + (‖z-outer.c‖:ℂ)*Complex.I))
  rw [up_axis]
  change 400 ≤ B.bed (0,17/20+‖z-outer.c‖)
  change ‖z-outer.c‖ ∈ Ioo (1/10:ℝ) (3/20) at hz
  exact B.bed_rail ⟨by linarith [hz.1],by linarith [hz.2]⟩

def gap := G.φ 400-G.φ (201+B.δ)

theorem gap_pos : 0 < G.gap := sub_pos.mpr (G.inc (by linarith [B.δ_small]))

theorem sight (h : ‖z-hub‖ < 1/40) (y : ℂ) (hy : y ∉ box) (t : ℝ)
    (ht : t ∈ Ioo (0:ℝ) 1) (hw : ‖Spiral.along z y t - outer.c‖ < outer.q) :
    (1-t)*G.φ (201+B.δ)+t*800 ≤ G.φ 400 := by
  let w := Spiral.along z y t
  have hi : ‖w-hub‖ < 3/20 := hw
  have hs := norm_sub_le (w-hub) (z-hub)
  rw [sub_sub_sub_cancel_right,
    show ‖w-z‖ = _ from along_dist z y ht.1.le] at hs
  have hx : 1 ≤ ‖y-z‖ := by
    linarith [box_radius hy,norm_sub_norm_le y z,norm_sub_norm_le z hub,hub_norm]
  have hu : t ≤ 1/4 := by linarith [mul_le_mul_of_nonneg_left hx ht.1.le]
  have hq : G.φ (201+B.δ) ≤ 800 :=
    (G.inc.monotone (by linarith [B.δ_small] : 201+B.δ ≤ 800)).trans_eq G.summit
  linarith [G.room,mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hq)]

theorem screen : Shield box 800 G.gap (G.face false) (G.face true) := by
  refine ⟨G.gap_pos,?_⟩
  intro z _ hn
  have h : ¬ ∀ v ∈ B.A, ¬ B.patch v (B.azimuth z) := fun h => hn (G.common h)
  push Not at h
  obtain ⟨v,hv,hp⟩ := h
  have hi := B.patch_close hv hp
  rw [B.azimuth_rad] at hi
  apply outer.blocks (by change ‖z-hub‖ < 1/10;linarith) Complex.norm_I
    (fun w hw => inner_sub (outer_fits.fits w hw)) G.gap_pos
    (max_le (G.face_low false hv hp) (G.face_low true hv hp)) (G.sight hi)
  intro w hw he
  have hlo := G.face_high false hw he
  have hg := G.gap_pos
  refine ⟨G.remote (by
    change ‖w-hub‖ ∈ Ioo (1/10:ℝ) (3/20) at hw;linarith [hw.1]),hlo,?_⟩
  change G.φ (201+B.δ) + G.gap * (2*(3/20)) ≤ G.face false w
  unfold gap at *
  linarith

theorem images : SameImages box 800 G.gap (profile3D (G.mountain false))
    (profile3D (G.mountain true)) :=
  G.screen.images box_convex box_bound (G.face_pos false) (G.face_pos true)

end Grade
end Water.Trade
