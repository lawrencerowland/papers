import Water.AroundSite

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff
namespace Water.Precision
open Paired Paired.Sard Paired.Layout
open Spiral Wrap
open Trade

variable (B : Board) (k : Bool) {p : Plane}

def emptyAt (p : Plane) := ∀ v ∈ B.A, (3/2)*B.η < ‖xy.symm p-B.site v‖

theorem no_pocket (hp : emptyAt B p) : ∀ v ∈ B.cuts, ¬B.pocket v p.1 p.2 := by
  intro v hv hh
  have h := hp v (B.mem_cuts.mp hv).2
  have he : ‖xy.symm p-B.site v‖^2 = (p.1-v.re)^2+(p.2-B.row v)^2 :=
    B.patch_sq v (xy.symm p)
  nlinarith [hh.1,hh.2,sq_abs (p.1-v.re),sq_abs (p.2-B.row v),B.pos,
    abs_nonneg (p.1-v.re),abs_nonneg (p.2-B.row v)]

theorem raw_clear (hp : emptyAt B p) :
    raw B k p = taper p.1 * (B.R p.2 - B.crown p.2 * (p.1-B.route p.2)^2) := by
  have he := hp 0 B.zero
  rw [B.site_zero] at he
  have h : ∀ v ∈ B.A, ¬B.patch v (xy.symm p) := by
    intro v hv ha
    unfold Board.patch at ha
    linarith [hp v hv,B.pos,B.r_small]
  have hq : B.η ≤ ‖xy.symm p-hub‖ := by
    change B.η ≤ ‖xy.symm p-axle B.b‖
    linarith [B.pos]
  rw [raw,pivot_identity B hq,ContinuousLinearEquiv.apply_symm_apply,B.land_far k h,
    Board.bed,B.cost_plain (no_pocket B hp)]

theorem middle_formula (hp : emptyAt B p) (hy : |p.2-B.b| < 3*B.η) (x : ℝ) :
    raw B k p = datum p+B.η^2*ribbon (zoom B.η (B.η,0) (x,B.b) p) := by
  have hu : |p.2-B.b| ≤ 1/20 := by linarith [B.cap]
  rw [raw_clear B k hp,(B.crown_zero hu).1,zero_mul,sub_zero,B.R_inner hu]
  change taper p.1 * (200 + B.η^2*(p.2-B.b)^2 + B.η^2*(1-B.η^2)*
    Trade.ramp (((p.2-B.b)/B.η)^2)) = _
  unfold ribbon datum zoom
  simp only [Prod.smul_snd,Prod.snd_sub,smul_eq_mul,div_eq_mul_inv,Board.b,mul_comm B.η⁻¹]
  ring

theorem outside_formula (hp : emptyAt B p) (hy : 2*B.η < |p.2-B.b|) :
    raw B k p = datum p+(1:ℝ)^2*outside (zoom 1 (B.η,0) (0,0) p) := by
  have he : B.R p.2 = background B.η p.2 := by
    rw [Board.R,B.shelf_full hy.le]
    rfl
  rw [raw_clear B k hp,he,datum]
  change taper p.1 * (background B.η p.2 - B.crown p.2*(p.1-B.route p.2)^2) =
    taper p.1 * 200 + (1:ℝ)^2*(taper p.1 *
      (background B.η p.2 - B.crown p.2*(p.1-B.route p.2)^2 - 200))
  ring

theorem in_scale : B.η ∈ Ioc (0:ℝ) 1 := ⟨B.pos,by linarith [B.cap]⟩

theorem parameter (k : Bool) : ‖(B.η,dose k)‖ ≤ 1 := by
  have hh := dose_range k
  rw [Prod.norm_def]
  simp only [Real.norm_eq_abs,abs_of_pos B.pos,abs_of_nonneg hh.1]
  exact max_le (in_scale B).2 hh.2

theorem distance_cont (v : ℂ) : Continuous (fun p => ‖xy.symm p-B.site v‖) :=
  (xy.symm.continuous.sub continuous_const).norm

theorem local_piece (hp : p ∈ frame) :
    Piece through (raw B k) p ∨ Piece auxiliary (raw B k) p ∨
    Piece ribbon (raw B k) p ∨ Piece outside (raw B k) p := by
  by_cases ha : ∃ v ∈ B.A, ‖xy.symm p-B.site v‖ < 2*B.η
  · obtain ⟨v,hv,hs⟩ := ha
    have ht := (distance_cont B v).continuousAt.eventually (gt_mem_nhds hs)
    have hm : ‖p-xy (B.site v)‖ ≤ 4*B.η :=
      (plane_norm p _).trans (by linarith [B.pos])
    by_cases hzero : v = 0
    · left;subst v
      rw [B.site_zero] at hm
      exact make_piece (c := xy hub) hp (in_scale B) (parameter B k) hm
        (ht.mono fun _ hu => turn_formula B k hu)
    right;left
    exact make_piece hp (in_scale B) (parameter B (B.colour v == k)) hm
      (ht.mono fun _ hu => aux_formula B k (B.mem_cuts.mpr ⟨hzero,hv⟩) hu)
  push Not at ha
  have he : ∀ᶠ q in 𝓝 p, emptyAt B q := by
    rw [show emptyAt B = fun q => ∀ v ∈ B.A, (3/2)*B.η < ‖xy.symm q-B.site v‖ by rfl,
      Finset.eventually_all]
    intro v hv
    exact (distance_cont B v).continuousAt.eventually (lt_mem_nhds
      (show (3/2)*B.η < ‖xy.symm p-B.site v‖ by linarith [ha v hv,B.pos]))
  have hu : Continuous (fun q : Plane => |q.2-B.b|) := by fun_prop
  right;right
  rcases lt_or_ge |p.2-B.b| (3*B.η) with h|h
  · left
    apply make_piece (c := (p.1,B.b)) hp (in_scale B) (parameter B false)
    · change max |p.1-p.1| |p.2-B.b| ≤ _
      rw [sub_self,abs_zero,max_le_iff]
      constructor <;> linarith [B.pos]
    filter_upwards [he,hu.continuousAt.eventually (gt_mem_nhds h)] with q hq hy
    exact middle_formula B k hq hy p.1
  right
  apply make_piece (c := (0,0)) hp (show (1:ℝ) ∈ Ioc (0:ℝ) 1 from ⟨zero_lt_one,le_rfl⟩)
    (parameter B false)
  · change ‖p-0‖ ≤ _
    rw [sub_zero];linarith [norm_frame hp]
  have hs : 2*B.η < |p.2-B.b| := by linarith [B.pos]
  filter_upwards [he,hu.continuousAt.eventually (lt_mem_nhds hs)] with q hq hy
  exact outside_formula B k hq hy

theorem uniform_raw {n : ℕ} (hn : n ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Board) (k : Bool) (p : Plane), p ∈ frame →
      ‖iteratedFDeriv ℝ n (raw B k) p‖ ≤ C := by
  obtain ⟨a,ha,h₁⟩ := piece_bound through_smooth hn
  obtain ⟨b,hb,h₂⟩ := piece_bound auxiliary_smooth hn
  obtain ⟨c,hc,h₃⟩ := piece_bound ribbon_smooth hn
  obtain ⟨d,hd,h₄⟩ := piece_bound outside_smooth hn
  refine ⟨a+b+c+d,by positivity,?_⟩
  intro A u z hz
  rcases local_piece A u hz with h|h|h|h
  · linarith only [h₁ _ z hz h,hb,hc,hd]
  · linarith only [h₂ _ z hz h,ha,hc,hd]
  · linarith only [h₃ _ z hz h,ha,hb,hd]
  linarith only [h₄ _ z hz h,ha,hb,hc]

end Water.Precision
