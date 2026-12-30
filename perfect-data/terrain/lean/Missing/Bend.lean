import Missing.Slope

/-! Cost of rounding off the corner. This lower bound concerns the
constructed sections, not every terrain compatible with the same law. -/

noncomputable section
open Filter MeasureTheory Set Topology Real Paired
open scoped ContDiff

namespace Missing

open Paired.Sard Paired.Layout Metric
variable {E : Set ℝ} {x y u v : ℝ}

/-- Two mean-value estimates. The deficit is the distance in height from
the point of known slope to an upper bound. -/
theorem fast_bend {F : ℝ → ℝ} {c d m x : ℝ} (hf : ContDiff ℝ ∞ F)
    (hc : 0 < c) (hd : 0 < d) (hb : ∀ y, F y ≤ m+d)
    (he : F x = m) (hs : deriv F x = -c) :
    ∃ z ∈ Ioo (x-2*d/c) x, deriv (deriv F) z ≤ -(c^2)/(4*d) := by
  let a := x-2*d/c
  have ha : a < x := sub_lt_self _ (by positivity)
  obtain ⟨u,hu,h₁⟩ := exists_deriv_eq_slope F ha hf.continuous.continuousOn
    (hf.differentiable (by simp)).differentiableOn
  have hu' : -c/2 ≤ deriv F u := by
    rw [h₁,he,le_div_iff₀ (sub_pos.mpr ha)]
    have hq : -c/2*(x-a) = -d := by unfold a; field_simp; ring
    rw [hq]
    linarith [hb a]
  have hdf : ContDiff ℝ ∞ (deriv F) := (hf.of_le (m := (∞ : WithTop ℕ∞)+1) (by simp)).deriv'
  obtain ⟨z,hz,h₂⟩ := exists_deriv_eq_slope (deriv F) hu.2 hdf.continuous.continuousOn
    (hdf.differentiable (by simp)).differentiableOn
  refine ⟨z,⟨hu.1.trans hz.1,hz.2⟩,?_⟩
  rw [h₂,hs,div_le_iff₀ (sub_pos.mpr hu.2)]
  have hb' : x-u ≤ 2*d/c := by unfold a at hu;linarith [hu.1]
  calc
    _ ≤ -c/2 := by linarith
    _ = -(c^2)/(4*d)*(2*d/c) := by field_simp;ring
    _ ≤ _ := mul_le_mul_of_nonpos_left hb' (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

namespace Cut
variable {E : Set ℝ} {P : Plan E} (W : Cut P) {p : Plane} {x y u v : ℝ}

theorem rapid :
    ∃ z ∈ Ioo (-W.cross) W.cross, deriv (deriv W.trace) z ≤
      -(P.steepness^2)/(4*(bestPass W.hill-P.m)) := by
  let Δ := bestPass W.hill-P.m
  have he : Δ = (P.M-P.m)*W.z := by unfold Δ; rw [W.pass,Source.metres]; ring
  have hd : 0 < Δ := he.symm ▸ mul_pos (sub_pos.mpr P.gap) W.zpos
  have hs : ∀ y, W.trace y ≤ P.m+Δ := by
    intro y
    unfold Δ
    rw [add_sub_cancel, W.pass,← P.Φ_core (show W.z ∈ Icc (0:ℝ) 1 from ⟨W.zpos.le,W.zle⟩)]
    exact W.barrier _
  obtain ⟨u,hu,hf⟩ := fast_bend W.trace_smooth P.steep_pos hd hs
    W.cross_value W.cross_speed
  have hle : P.k * W.z ≤ W.τ := mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (smoothTransition.nonneg _)) P.kpos.le
  have hl : Δ/P.steepness ≤ W.cross := by
    rw [he,Plan.steepness,cross]
    have hh := P.kpos
    have hD := P.Dpos
    have hg := sub_pos.mpr P.gap
    field_simp
    linarith
  exact ⟨u,⟨by linarith [hu.1,show 2*Δ/P.steepness = 2*(Δ/P.steepness) by ring],hu.2⟩,hf⟩

end Cut

theorem cross_limit {P : Plan E} (W : ℕ → Cut P)
    (h : Tendsto (fun n => bestPass (W n).hill) atTop (𝓝 P.m)) :
    Tendsto (fun n => (W n).cross) atTop (𝓝 0) := by
  let G := fun u => P.k*(P.h u + smoothTransition u)/P.D₀
  have hc : Continuous G :=
    (continuous_const.mul (P.smooth.continuous.add smoothTransition.continuous)).div_const _
  have hz : G 0 = 0 := by simp [G,P.start _ le_rfl]
  have ht := hc.continuousAt.tendsto.comp (cut_limit W h)
  rw [hz] at ht
  refine tendsto_const_nhds.squeeze' ht (Eventually.of_forall fun n => (W n).cross_pos.le) ?_
  exact Eventually.of_forall (fun n => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (smoothTransition.monotone
      (sub_le_self _ (W n).hp.1.le))) P.kpos.le) P.Dpos.le)

/-- The same law and witnesses can be chosen with a sharp limiting cross
section. Only a fixed segment of the line x = 0 is asserted to converge. -/
theorem halving_corner :
    ∃ (μ : Measure ℝ) (F : ℕ → Sard.Plane → ℝ) (a c : ℝ),
      choices μ = range level ∧ (400:ℝ) ∉ choices μ ∧ sparseAt μ 400 ∧
      (∀ n, Admissible (F n) ∧ Measure.map (F n) ground = μ ∧ bestPass (F n) = level n) ∧
      0 < a ∧ a < 2 ∧ 0 < c ∧
      (∀ n, ∀ x ∈ Icc (-a) a, ∀ y ∈ Icc (-a) a,
        |F n (0,x) - F n (0,y)| ≤ c*|x-y|) ∧
      (∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧
        ∀ n, b n ∈ Ioo (0:ℝ) (1/4) ∧ F n (0,b n) = 400 ∧
          deriv (fun y => F n (0,y)) (b n) = -c ∧
          ∃ z ∈ Ioo (-(b n)) (b n),
            deriv (deriv (fun y => F n (0,y))) z ≤ -(c^2)*2^n/200) ∧
      TendstoUniformlyOn (fun n y => F n (0,y)) (fun y => 400-c*|y|)
        atTop (Icc (-a) a) ∧
      ¬ DifferentiableAt ℝ (fun y : ℝ => 400-c*|y|) 0 := by
  have hn : heights.Nontrivial :=
    ⟨400,height_first.1,level 0,Or.inr ⟨0,rfl⟩,(level_gt _).ne⟩
  obtain ⟨P⟩ := has_plan (E := heights)
    ⟨level_limit.isCompact_insert_range,hn.nonempty,heights_in,heights_box⟩ hn
  have hm : P.m = 400 := P.first.unique height_first
  have hcut (n : ℕ) : ∃ W : Cut P, P.metres (P.h W.r) = level n := by
    apply cut_for
    rw [hm]
    exact ⟨Or.inr ⟨n,rfl⟩,(level_gt n).ne'⟩
  choose W hW using hcut
  have he : choices (Measure.map (W 0).hill ground) = range level := by
    rw [all_cuts,hm,heights]
    ext x
    simp only [mem_diff,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro ⟨hx,hx'⟩
      exact hx.resolve_left hx'
    exact fun hx => ⟨Or.inr hx,fun h' => absent (h' ▸ hx)⟩
  have hb (n : ℕ) : bestPass (W n).hill = level n := (W n).pass.trans (hW n)
  have ht : Tendsto (fun n => bestPass (W n).hill) atTop (𝓝 P.m) := by
    rw [funext hb,hm]
    exact level_limit
  have hw : P.width < 2 := (min_le_left _ _).trans_lt (by norm_num : (1:ℝ)/8 < 2)
  have hsharp : P.sharp = fun y => 400-P.steepness*|y| := by
    funext y
    rw [Plan.sharp,hm]
  refine ⟨_,fun n => (W n).hill,P.width,P.steepness,he,by rw [he];exact absent,
    by rw [← hm]; exact (W 0).sparse,
    fun n => ⟨(W n).admissible,(W n).area_equal (W 0),hb n⟩,P.width_pos,hw,P.steep_pos,?_,?_,?_,?_⟩
  · exact fun n _ hx _ hy => (W n).section_slope (abs_le.mpr hx) (abs_le.mpr hy)
  · refine ⟨fun n => (W n).cross,cross_limit W ht,?_⟩
    intro n
    obtain ⟨z,hz,hh⟩ := (W n).rapid
    rw [hb,hm,level,add_sub_cancel_left] at hh
    refine ⟨⟨(W n).cross_pos,(W n).cross_small⟩,(W n).cross_value.trans hm,
      (W n).cross_speed,z,hz,hh.trans (le_of_eq ?_)⟩
    field_simp
    ring
  · simpa only [hsharp] using section_limit W ht
  simpa only [hsharp] using P.corner

end Missing
