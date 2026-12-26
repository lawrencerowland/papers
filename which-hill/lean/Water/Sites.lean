import Water.Switch

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Trade
open Paired Paired.Sard Paired.Layout
open Spiral Wrap

/-! Offsets in a small disc, separated from both axes except for the
first site. Auxiliary sites need only be separated in the plane. -/

def centreY : ℝ := 17/20
def hub := axle centreY
theorem hub_norm : ‖hub‖ = 17/20 := by
  have he : hub = ((17/20:ℝ):ℂ)*Complex.I := by apply Complex.ext <;> norm_num [hub,centreY]
  rw [he,norm_mul,Complex.norm_real,Complex.norm_I,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  ring

structure Board where
  A : Finset ℂ
  colour : ℂ → Bool
  θ : ℝ
  η : ℝ
  zero : 0 ∈ A
  start : colour 0 = true
  small : ∀ z ∈ A, ‖z‖ < 1/100
  pos : 0 < η
  cap : η ≤ 1/1000
  gap : ∀ z ∈ A, ∀ w ∈ A, z ≠ w → 8*η ≤ ‖z-w‖
  axes : ∀ z ∈ A, z ≠ 0 → 4*η ≤ |z.re| ∧ 4*η ≤ |z.im|

theorem board_exists (D : Finset ℂ) (hd : ∀ d ∈ D, d ≠ 0) :
    ∃ B : Board, ∀ d ∈ D, Matches B.A B.colour (cis B.θ*d) := by
  obtain ⟨θ,hθ⟩ := incline D hd
  obtain ⟨A,c,h⟩ := array_build D θ hθ (1/100) (by norm_num)
  let E := ((A:Set ℂ) ×ˢ (A:Set ℂ)) ∩ {p : ℂ × ℂ | p.1 ≠ p.2}
  have hE : IsCompact E := ((A.finite_toSet.prod A.finite_toSet).inter_of_left _).isCompact
  let F := fun p : ℂ × ℂ => |p.1.im - p.2.im|
  have hc : Continuous F :=
    ((Complex.continuous_im.comp continuous_fst).sub
      (Complex.continuous_im.comp continuous_snd)).abs
  have hp (p : ℂ × ℂ) (he : p ∈ E) : 0 < F p :=
    abs_pos.mpr (sub_ne_zero.mpr (fun eq => he.2 (h.rows _ he.1.1 _ he.1.2 eq)))
  obtain ⟨m,hm,hs⟩ := hE.exists_forall_le' hc.continuousOn hp
  have hK : IsCompact ((A.erase 0 : Finset ℂ) : Set ℂ) := (A.erase 0).finite_toSet.isCompact
  obtain ⟨n,hn,ht⟩ := hK.exists_forall_le' Complex.continuous_re.abs.continuousOn
    (fun z hz => abs_pos.mpr (h.off z (Finset.mem_erase.mp hz).2 (Finset.mem_erase.mp hz).1))
  let η := min (min (m/8) (n/4)) (1/1000)
  have he : 0 < η := by unfold η;positivity
  have hm8 : 8*η ≤ m := by
    unfold η
    linarith [min_le_left (min (m/8) (n/4)) (1/1000),min_le_left (m/8) (n/4)]
  have hn4 : 4*η ≤ n := by
    unfold η
    linarith [min_le_left (min (m/8) (n/4)) (1/1000),min_le_right (m/8) (n/4)]
  refine ⟨⟨A,c,θ,η,h.zero,h.start,h.small,he,min_le_right ..,?_,?_⟩,h.match_dir⟩
  · intro z hz w hw hne
    apply le_trans (hm8.trans (hs (z,w) ⟨⟨hz,hw⟩,hne⟩))
    exact Complex.abs_im_le_norm (z-w)
  intro z hz hne
  refine ⟨hn4.trans (ht z (Finset.mem_erase.mpr ⟨hne,hz⟩)),?_⟩
  have hu := hs (z,0) ⟨⟨hz,h.zero⟩,hne⟩
  simp [F] at hu
  linarith

namespace Board

variable (B : Board) {v w z : ℂ} {x y : ℝ}

def b (_ : Board) := centreY
def r := B.η/8
def row (v : ℂ) := B.b + v.im
def site (v : ℂ) := axle B.b + v
def pocket (v : ℂ) (x y : ℝ) := |x-v.re| < B.η ∧ |y-B.row v| < B.η
def patch (v z : ℂ) := ‖z-B.site v‖ < B.r

theorem b_eq : B.b = 17/20 := rfl
theorem b_range : 4/5 < B.b ∧ B.b < 1 := by norm_num [B.b_eq]
theorem r_pos : 0 < B.r := div_pos B.pos (by norm_num)
theorem r_small : B.r < B.η := by unfold r;linarith [B.pos]
theorem r_bound : B.r < 1/1000 := B.r_small.trans_le B.cap

@[simp] theorem row_zero : B.row 0 = B.b := by simp [row]
@[simp] theorem site_re (v : ℂ) : (B.site v).re = v.re := by simp [site]
@[simp] theorem site_im (v : ℂ) : (B.site v).im = B.row v := by simp [site,row]
@[simp] theorem site_zero : B.site 0 = axle B.b := by simp [site]

theorem small_re (hv : v ∈ B.A) : |v.re| < 1/100 :=
  (Complex.abs_re_le_norm _).trans_lt (B.small v hv)
theorem small_im (hv : v ∈ B.A) : |v.im| < 1/100 :=
  (Complex.abs_im_le_norm _).trans_lt (B.small v hv)


theorem pocket_close (h : B.pocket v x y) :
    ‖xy.symm (x,y) - B.site v‖ < 2*B.η := by
  have he : ‖xy.symm (x,y)-B.site v‖^2 = (x-v.re)^2 + (y-B.row v)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,site_re,site_im]
    rw [pow_two (x-v.re),pow_two (y-B.row v)]
    rfl
  nlinarith [h.1,h.2,sq_abs (x-v.re),sq_abs (y-B.row v),B.pos,
    abs_nonneg (x-v.re),abs_nonneg (y-B.row v)]

theorem site_dist (v w : ℂ) : ‖B.site v-B.site w‖ = ‖v-w‖ := by
  rw [site,site,add_sub_add_left_eq_sub]

theorem pocket_unique (hv : v ∈ B.A) (hw : w ∈ B.A)
    (h1 : B.pocket v x y) (h2 : B.pocket w x y) : v = w := by
  by_contra hn
  have hh := norm_sub_le (xy.symm (x,y)-B.site v) (xy.symm (x,y)-B.site w)
  rw [sub_sub_sub_cancel_left,B.site_dist,norm_sub_rev] at hh
  linarith [B.gap v hv w hw hn,B.pocket_close h1,B.pocket_close h2,B.pos]

theorem pocket_x (hv : v ∈ B.A) (hn : v ≠ 0) (h : B.pocket v x y) :
    3*B.η < |x| ∧ |x| < 1/50 := by
  constructor <;> linarith [abs_sub_abs_le_abs_sub v.re x,abs_sub_comm v.re x,
    abs_sub_abs_le_abs_sub x v.re,h.1,(B.axes v hv hn).1,B.small_re hv,B.cap]

theorem pocket_y (hv : v ∈ B.A) (hn : v ≠ 0) (h : B.pocket v x y) :
    3*B.η < |y-B.b| ∧ |y-B.b| < 1/50 := by
  have hj : |y-B.b-v.im| < B.η := by rw [sub_sub];exact h.2
  constructor <;> linarith [abs_sub_abs_le_abs_sub v.im (y-B.b),abs_sub_comm v.im (y-B.b),
    abs_sub_abs_le_abs_sub (y-B.b) v.im,(B.axes v hv hn).2,B.small_im hv,B.cap]

theorem coords (h : B.patch v z) :
    |z.re-v.re| < B.r ∧ |z.im-B.row v| < B.r := by
  have hh := (Complex.abs_re_le_norm (z-B.site v)).trans_lt h
  have hv := (Complex.abs_im_le_norm (z-B.site v)).trans_lt h
  simpa using And.intro hh hv

theorem in_pocket (h : B.patch v z) : B.pocket v z.re z.im :=
  ⟨(B.coords h).1.trans B.r_small,(B.coords h).2.trans B.r_small⟩

theorem patch_unique (hv : v ∈ B.A) (hw : w ∈ B.A)
    (h1 : B.patch v z) (h2 : B.patch w z) : v = w :=
  B.pocket_unique hv hw (B.in_pocket h1) (B.in_pocket h2)

theorem site_close (hv : v ∈ B.A) : ‖B.site v-hub‖ < 1/100 := by
  change ‖B.site v-axle B.b‖ < 1/100
  rw [site,add_sub_cancel_left]
  exact B.small _ hv

theorem patch_close (hv : v ∈ B.A) (h : B.patch v z) : ‖z-hub‖ < 1/40 := by
  have hh := norm_sub_le (z-B.site v) (hub-B.site v)
  rw [sub_sub_sub_cancel_right,norm_sub_rev hub] at hh
  unfold patch at h
  linarith [B.site_close hv,B.r_bound]

end Board
end Water.Trade
