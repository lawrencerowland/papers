import Water.Shrink
import Water.Resolution
import Water.Decide

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Water.Detour
open Paired Paired.Sard

variable {K J : Set Plane} {p q r : Plane} {s t d e a b c : ℝ} {f : Plane → ℝ}

open Real
variable {L C : ℝ}

theorem in_box {x y : ℝ} (hx : x ∈ strip) (hy : y ∈ strip) : (x,y) ∈ frame := by
  rw [← square_eq]
  exact ⟨hx,hy⟩

theorem restrict_line (hf : Admissible f) (hl : Scan.Slope L f) {g : ℝ → Plane} {v : Plane}
    (hm : MapsTo g strip frame) (hd : ∀ x, HasDerivAt g v x)
    (he : ∀ x y, dist (g x) (g y) = |x-y|) (hv : ‖v‖ = 1) :
    Controlled L (f ∘ g) := by
  have hh (x) := (hf.smooth.differentiable (by simp) (g x)).hasFDerivAt.comp_hasDerivAt x (hd x)
  refine ⟨fun x => (hh x).differentiableAt,?_⟩
  intro x hx y hy
  have hk := ContinuousLinearMap.le_of_opNorm_le _ (hl _ (hm hx) _ (hm hy)) v
  rwa [ContinuousLinearMap.sub_apply,Real.norm_eq_abs,hv,mul_one,he,
    ← (hh x).deriv,← (hh y).deriv] at hk

theorem axes (hf : Admissible f) (hl : Scan.Slope L f) : Axes L f := by
  constructor
  · intro x hx
    apply restrict_line hf hl (g := fun y => (x,y)) (v := (0,1)) (fun _ hy => in_box hx hy)
    · intro y; exact (hasDerivAt_const y x).prodMk (hasDerivAt_id' _)
    · intro s t; simp [Prod.dist_eq,Real.dist_eq,abs_nonneg]
    simp [Prod.norm_def]
  intro y hy
  apply restrict_line hf hl (g := fun x => (x,y)) (v := (1,0)) (fun _ hx => in_box hx hy)
  · intro x; exact (hasDerivAt_id' _).prodMk (hasDerivAt_const x y)
  · intro s t; simp [Prod.dist_eq,Real.dist_eq,abs_nonneg]
  simp [Prod.norm_def]

theorem automatic (hf : Admissible f) : ∃ C : ℝ, 0 < C ∧ Axes (C^2) f := by
  have hh : ContDiff ℝ ∞ (fderiv ℝ f) := hf.smooth.fderiv_right (by simp)
  obtain ⟨L,hL⟩ := frame_compact.exists_bound_of_continuousOn
    (hh.continuous_fderiv (by simp)).continuousOn
  have hp : 0 < max 1 L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨√(max 1 L),sqrt_pos.mpr hp,axes hf ?_⟩
  rw [sq_sqrt hp.le]
  intro x hx y hy
  have hconv : Convex ℝ frame := by rw [← square_eq]; exact (convex_Icc _ _).prod (convex_Icc _ _)
  rw [dist_eq_norm]
  exact hconv.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hh.differentiable (by simp) z)
    (fun z hz => (hL z hz).trans (le_max_right _ _)) hy hx

theorem walk_of_trip (T : Trip (dry f a) P Q d) :
    ∃ X Y, Walk X Y ∧ (∀ t ∈ times, a ≤ f (X t,Y t)) ∧
      (∀ u v, span (X u,Y u) (X v,Y v) ≤ (d/2)*|u-v|) := by
  let γ := fun t => T.go (d/2*(t+1))
  have hc : Continuous γ := T.lipschitz.continuous.comp (by fun_prop)
  have ha : γ (-1) = P := by simp [γ,T.start]
  have hb : γ 1 = Q := by rw [show γ 1 = T.go d by unfold γ;congr 1;ring,T.stop]
  refine ⟨fun t => (γ t).1,fun t => (γ t).2,
    ⟨hc.fst.continuousOn,hc.snd.continuousOn,by simp [ha,P],by simp [ha,P],
      by simp [hb,Q],by simp [hb,Q],?_⟩,fun _ _ => (T.inside _).2,?_⟩
  · intro t _
    have hi : γ t ∈ frame := (T.inside _).1
    rwa [← square_eq] at hi
  intro u v
  apply (T.bound (d/2*(u+1)) (d/2*(v+1))).trans
  rw [← mul_sub,add_sub_add_right_eq_sub,abs_mul,abs_of_nonneg (div_nonneg T.nonneg (by norm_num))]

theorem forced (hf : Admissible f)
    (hi : moment (bestPass f) (Measure.map f ground) ≠ ⊤) :
    ∃ d, crosses f (bestPass f) d ∧ bestPass f ∈ floors f := by
  obtain ⟨C,hc,h⟩ := automatic hf
  have hs := exact_walk hf hc h hi
  obtain ⟨X,Y,hw,he,_⟩ := walk_of_trip hs.some
  exact ⟨_,hs,X,Y,hw,he⟩

theorem limit_iff (hf : Continuous f) :
    (∃ d, crosses f s d) ↔ ∃ d, ∀ δ : ℝ, 0 < δ → crosses f (s-δ) d := by
  constructor
  · rintro ⟨d,h⟩
    exact ⟨d,fun _ hd => lower h (sub_le_self _ hd.le)⟩
  rintro ⟨d,h⟩
  exact ⟨d,close_floor hf h⟩

theorem unbounded (hf : Continuous f) (hs : s ∉ floors f) (D : ℝ) :
    ∃ ε > (0:ℝ), ∀ δ ∈ Ioc (0:ℝ) ε, ∀ d, crosses f (s-δ) d → D < d := by
  have h : ¬ ∀ δ : ℝ, 0 < δ → crosses f (s-δ) D := by
    intro he
    obtain ⟨X,Y,hw,hx,_⟩ := walk_of_trip (close_floor hf he).some
    exact hs ⟨X,Y,hw,hx⟩
  push Not at h
  obtain ⟨ε,hε,hx⟩ := h
  exact ⟨ε,hε,fun _ hd _ he => lt_of_not_ge fun h' =>
    hx (lower (longer he h') (sub_le_sub_left hd.2 _))⟩

open Last

theorem winding {u : ℝ} (hu : u ≠ 0) (D : ℝ) :
    ∃ ε > (0:ℝ), ∀ δ ∈ Ioc (0:ℝ) ε,
      (∃ d, crosses (hill u) (400-δ) d) ∧
      ∀ d, crosses (hill u) (400-δ) d → D < d := by
  obtain ⟨hf,_,he,ha,_⟩ := outcome u
  have hs : (400 : ℝ) ∉ floors (hill u) := by simp [ha,hu]
  obtain ⟨ε,hε,hw⟩ := unbounded hf.smooth.continuous hs D
  exact ⟨ε,hε,fun δ hd => ⟨known hf (by rw [he]; exact sub_lt_self _ hd.1),hw δ hd⟩⟩

theorem infinite_even_when_attained (u : ℝ) :
    moment 400 (Measure.map (hill u) ground) = ⊤ := by
  rw [unchanged u 1]
  obtain ⟨hf,_,he,ha,_⟩ := outcome 1
  by_contra h
  rw [← he] at h
  obtain ⟨_,_,hw⟩ := forced hf h
  rw [he,ha] at hw
  norm_num at hw

end Water.Detour
