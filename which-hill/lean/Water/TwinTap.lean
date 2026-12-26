import Water.SixRead

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}

variable {i j h w M : ℝ}

/-! Two offsets give a finite list even if both miss the ridge.
At such a reply the centre is one of three possible values. -/

def twin (k z w : ℝ) := {u | u ∈ Icc (97:ℝ) 100 ∧
  landscape u (k⁻¹,1/16) = z ∧ landscape u (k⁻¹,-1/16) = w}

theorem fixed_shift
    (hf : ∀ a : ℝ, {u | u ∈ Icc (97:ℝ) 100 ∧ location u k⁻¹ = a}.Finite)
    (a : ℝ) : {u | u ∈ Icc (97:ℝ) 100 ∧ unitShift k u = a}.Finite := by
  apply (hf (a/16)).subset
  rintro u ⟨hu,he⟩
  refine ⟨hu,?_⟩
  unfold unitShift at he
  linarith

theorem twin_finite (hk : 128 ≤ k) (z w : ℝ)
    (hf : ∀ a : ℝ, {u | u ∈ Icc (97:ℝ) 100 ∧ location u k⁻¹ = a}.Finite) :
    (twin k z w).Finite := by
  have hs := fixed_shift hf
  by_cases h : ∃ u ∈ twin k z w, 0 < |unitShift k u| ∧ |unitShift k u| < 2
  · obtain ⟨u,⟨_,hz,hw⟩,hu,hh⟩ := h
    have pick : ∃ b : ℝ, |b| ≤ 1 ∧ |b-unitShift k u| < 1 ∧
        ∀ v ∈ twin k z w, landscape u (k⁻¹,b/16) = landscape v (k⁻¹,b/16) := by
      rcases lt_or_gt_of_ne (abs_pos.mp hu) with hl|hl
      · refine ⟨-1,by norm_num,abs_lt.mpr ⟨by linarith,by linarith [(abs_lt.mp hh).1]⟩,
          fun _ hv => hw.trans hv.2.2.symm⟩
      exact ⟨1,by norm_num,abs_lt.mpr ⟨by linarith [(abs_lt.mp hh).2],by linarith⟩,
        fun _ hv => hz.trans hv.2.1.symm⟩
    obtain ⟨b,hb,hi,he⟩ := pick
    apply ((hs (unitShift k u)).union (hs (2*b-unitShift k u))).subset
    intro v hv
    rcases one_offset hk hb hi (he v hv) with e|e
    · exact Or.inl ⟨hv.1,e.symm⟩
    exact Or.inr ⟨hv.1,by linarith⟩
  apply ((hs 0).union ((hs 2).union (hs (-2)))).subset
  intro u hu
  by_cases he : unitShift k u = 0
  · exact Or.inl ⟨hu.1,he⟩
  have hx : 2 ≤ |unitShift k u| :=
    le_of_not_gt fun hlt => h ⟨u,hu,abs_pos.mpr he,hlt⟩
  have hy : |unitShift k u| ≤ 2 := by
    rw [unitShift,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 16)]
    have hh := loc_bound u (show k⁻¹ ≤ 1/128 by rw [one_div];exact inv_anti₀ (by norm_num) hk)
    linarith
  rcases le_total 0 (unitShift k u) with ht|ht
  · rw [abs_of_nonneg ht] at hx hy
    exact Or.inr (Or.inl ⟨hu.1,le_antisymm hy hx⟩)
  rw [abs_of_nonpos ht] at hx hy
  exact Or.inr (Or.inr ⟨hu.1,by linarith⟩)

theorem twin_row (hk : 128 ≤ k) (z w M : ℝ)
    (hf : ∀ a : ℝ, {u | u ∈ Icc (97:ℝ) 100 ∧ location u k⁻¹ = a}.Finite) :
    ∃ j > M, InjOn (tap j) (twin k z w) := by
  obtain ⟨j,hj,hc,hn⟩ := second_row (twin_finite hk z w hf) (fun _ h => h.1)
    (tendsto_const_nhds (x := (0:ℝ))) (max 128 M)
  obtain ⟨hb,ha⟩ := max_lt_iff.mp hj
  exact ⟨j,ha,resolve_lit hb.le hc hn⟩

def lastTap (k j z w a : ℝ) : ℝ := by
  classical
  exact if h : ∃ u ∈ twin k z w, tap j u = a then h.choose else 99

theorem three_steps (p : Plane) (hp : 0 < p.1) :
    ∃ a ∈ frame, ∃ b ∈ frame, ∃ c : ℝ → ℝ → Plane,
      (∀ z w : ℝ, c z w ∈ frame) ∧
      ∃ getDial : ℝ → ℝ → ℝ → ℝ, ∀ t : ℝ, film t p ≠ reference p →
        let z := film t a
        let w := film t b
        getDial z w (film t (c z w)) = Compass.index t := by
  have hd := half_pos hp
  let M := max 128 (p.1/2)⁻¹
  obtain ⟨k,hm,hk,hf⟩ := useful_row M
  obtain ⟨hx,hi⟩ := line_position hd hm
  choose j hj he using fun z w => twin_row hk z w M hf
  refine ⟨(k⁻¹,1/16),⟨⟨hi.1.1,by norm_num⟩,⟨hi.2.1,by norm_num⟩⟩,
    (k⁻¹,-1/16),⟨⟨hi.1.1,by norm_num⟩,⟨hi.2.1,by norm_num⟩⟩,
    fun z w => ((j z w)⁻¹,0),fun z w => (line_position hd (hj z w)).2,
    fun z w => lastTap k (j z w) z w,?_⟩
  intro t ht z w
  have hb := (changed ht).2
  have hu : Compass.index t ∈ twin k z w :=
    ⟨index_range t,(full (p:=(k⁻¹,1/16)) (hx.2.trans hb) (hd.trans hb)).symm,
      (full (p:=(k⁻¹,-1/16)) (hx.2.trans hb) (hd.trans hb)).symm⟩
  have ha : tap (j z w) (Compass.index t) = film t ((j z w)⁻¹,0) :=
    (full (p:=((j z w)⁻¹,0)) ((line_position hd (hj z w)).1.2.trans hb) (hd.trans hb)).symm
  change lastTap k (j z w) z w (film t ((j z w)⁻¹,0)) = _
  unfold lastTap
  split
  next h => exact he z w h.choose_spec.1 hu (h.choose_spec.2.trans ha.symm)
  next h => exact (h ⟨_,hu,ha⟩).elim

end Water.Track
