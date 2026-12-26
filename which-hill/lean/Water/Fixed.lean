import Water.Rate

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient
namespace Water
open MountainPasses

/-! One fixed reference through all accuracies admits a strict improvement,
even with atoms. A monotone report has only finitely many large drops
on disjoint intervals. Two distant quarters of a sweep cannot share one jump. -/

variable {ω A : ℝ → ℝ} {M R δ a b r η : ℝ}
  {P Q : ℂ} {S : Set C(disc,ℝ)} {F G : C(disc,ℝ)}

theorem finite_marks (hA : Antitone A) (ha : ∀ x, A x ∈ Icc (0:ℝ) 1) (he : 0 < η) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ u v : ℝ, η ≤ A u - A v → (Icc u v ∩ E).Nonempty := by
  obtain ⟨T,ht,ht'⟩ := Metric.totallyBounded_iff.mp (isCompact_Icc (a := (0:ℝ)) (b := 1)).totallyBounded
    (η/2) (by positivity)
  let c := fun t => sSup {z | t ≤ A z}
  refine ⟨c '' T,ht.image c,?_⟩
  intro u v hd
  have huv : (A u + A v)/2 ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith [(ha u).1,(ha v).1],by linarith [(ha u).2,(ha v).2]⟩
  obtain ⟨t,ht⟩ := mem_iUnion.mp (ht' huv)
  obtain ⟨ht,hm⟩ := mem_iUnion.mp ht
  rw [mem_ball,Real.dist_eq,abs_lt] at hm
  have hu : u ∈ {z | t ≤ A z} := by change t ≤ A u; linarith [hm.1]
  have hv : ∀ z ∈ {z | t ≤ A z}, z ≤ v := by
    intro z hz
    change t ≤ A z at hz
    exact le_of_not_gt fun h => by linarith [hm.2,hA h.le]
  exact ⟨c t,⟨le_csSup ⟨v,hv⟩ hu,csSup_le ⟨u,hu⟩ hv⟩,mem_image_of_mem c ht⟩

theorem no_two_drops (hA : Antitone A) (ha : ∀ x, A x ∈ Icc (0:ℝ) 1) (he : 0 < η) :
    ∃ r > 0, ∀ u v w z : ℝ, v < w → z-u < r →
      η ≤ A u - A v → η ≤ A w - A z → False := by
  obtain ⟨E,hE,h⟩ := finite_marks hA ha he
  have hfin := (hE.prod hE).inter_of_left {p : ℝ × ℝ | p.1 < p.2}
  obtain ⟨r,hr,hh⟩ := hfin.isCompact.exists_forall_le' (f := fun p => p.2-p.1)
    (continuous_snd.sub continuous_fst).continuousOn (a := 0)
    (fun p hp => sub_pos.mpr hp.2)
  refine ⟨r,hr,?_⟩
  intro u v w z hvw hl huv hwz
  obtain ⟨x,⟨hux,hxv⟩,hx⟩ := h u v huv
  obtain ⟨y,⟨hwy,hyz⟩,hy⟩ := h w z hwz
  have hxy : r ≤ y-x := hh (x,y) ⟨⟨hx,hy⟩,hxv.trans_lt (hvw.trans_le hwy)⟩
  linarith

theorem error_times_J (hw : Modulus ω) (hd : 0 < δ) (hd' : δ ≤ 1) :
    δ * J ω δ ≤ 2*Real.sqrt δ := by
  let x := Real.sqrt δ
  have hx : 0 < x := Real.sqrt_pos.mpr hd
  have hx' : x ≤ 1 := Real.sqrt_le_one.mpr hd'
  have hi : J ω x ≤ (1-x) * (1/x) := by
    have hh := intervalIntegral.integral_mono_on hx' (int_recip hw hx hx' le_rfl)
      (intervalIntegrable_const (c := 1/x))
      (fun t ht => one_div_le_one_div_of_le hx (ht.1.trans
        (hw.id_le ⟨hx.le.trans ht.1,ht.2⟩)))
    rwa [intervalIntegral.integral_const,smul_eq_mul] at hh
  have hj : J ω δ ≤ 2*(1/x) := by
    have haux : (1-x) * (1/x) ≤ 1/x :=
      mul_le_of_le_one_left (by positivity) (by linarith)
    have hroot : J ω δ / 2 ≤ J ω x := J_sqrt hw hd hd'
    linarith
  apply (mul_le_mul_of_nonneg_left hj hd.le).trans
  change δ * (2 * (1/x)) ≤ 2*x
  have he : δ = x^2 := (Real.sq_sqrt hd.le).symm
  rw [he]
  field_simp
  exact le_rfl

theorem forced_drop (h : Family ω M R P Q S) (hw : Modulus ω)
    (hs : Survey S A univ δ) (hA : Antitone A) (hM : 1 ≤ M) (hR : R ≤ 1) (hd : 0 < δ)
    (hr : 32 * Real.sqrt δ ≤ R) (hJ : 4*J ω (R/32) + π*M < J ω δ)
    (hF : F ∈ S) (hG : G ∈ S) (ha : passMap P Q F ≤ a)
    (hab : a ≤ b) (hb : b ≤ passMap P Q G) :
    (b-a)*(J ω δ/(π*M)) < A (a-δ) - A (b+δ) := by
  have hm := one_pos.trans_le hM
  have hj := J_pos_threshold hw hm (lt_of_lt_of_le (by positivity) hr) hR hJ
  have hlow := margin hm hJ
  have hcost := general_cost h hw hM hR hd hr
  have hD : δ/δ < threshold ω M R δ := by
    rw [div_self hd.ne']
    linarith [div_pos hj (mul_pos Real.pi_pos hm)]
  obtain ⟨F',hf,hf'⟩ := h.intermediate hF hG ⟨ha,hab.trans hb⟩
  obtain ⟨G',hg,hg'⟩ := h.intermediate hF hG ⟨ha.trans hab,hb⟩
  have hl := local_sweep h hs hcost hd hD hf hg (by rwa [hf',hg'])
    (subset_univ _) (fun _ _ _ _ h' => hA h')
  rw [hf',hg',div_self hd.ne'] at hl
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlow.le (sub_nonneg.mpr hab)) hl

theorem fixed_aux (h : Family ω M R P Q S) (hw : Modulus ω)
    (hs : Survey S A univ δ) (hA : Antitone A) (hM : 1 ≤ M) (hR : R ≤ 1) (hd : 0 < δ)
    (hr : 32 * Real.sqrt δ ≤ R) (hJ : 4*J ω (R/32) + π*M < J ω δ)
    (hF : F ∈ S) (hG : G ∈ S)
    (hsplit : ∀ u v w z : ℝ, v < w → z-u < r →
      η/(4*(π*M)) ≤ A u - A v → η/(4*(π*M)) ≤ A w - A z → False)
    (hl : π*M / J ω δ + 2*δ ≤ r) (hdJ : 4 * (δ * J ω δ) < η) :
    passMap P Q G - passMap P Q F < η / J ω δ := by
  have hm := one_pos.trans_le hM
  have hj := J_pos_threshold hw hm (lt_of_lt_of_le (by positivity) hr) hR hJ
  let a := passMap P Q F
  let b := passMap P Q G
  let l := (b-a)/4
  change b-a < η / J ω δ
  have hh : b-a < π*M/J ω δ := noisy h hw hs hM hR hd hr hJ hF hG (subset_univ _)
  by_contra! hn
  have hlength : η ≤ (b-a) * J ω δ := (div_le_iff₀ hj).mp hn
  have hwide : δ < l := by
    apply lt_of_mul_lt_mul_right _ hj.le
    unfold l
    linarith
  have hc : η/(4*(π*M)) ≤ l*(J ω δ / (π*M)) := by
    unfold l
    field_simp
    linarith
  have h1 := forced_drop h hw hs hA hM hR hd hr hJ hF hG (a := a) (b := a+l)
    le_rfl (by linarith) (show a+l ≤ b by unfold l at *; linarith)
  have h2 := forced_drop h hw hs hA hM hR hd hr hJ hF hG (a := b-l) (b := b)
    (show a ≤ b-l by unfold l at *; linarith) (by linarith) le_rfl
  rw [add_sub_cancel_left] at h1
  rw [sub_sub_cancel] at h2
  exact hsplit (a-δ) (a+l+δ) (b-l-δ) (b+δ)
    (by unfold l at *; linarith) (by linarith) (hc.trans h1.le) (hc.trans h2.le)

/-- For one fixed survey, the improvement is little-o. No atomlessness,
continuity, bounded density or regularity of the report is assumed. -/
theorem fixed_report (hw : Modulus ω) (hdiv : osgood ω = ⊤)
    (hM : 1 ≤ M) (hR : 0 < R) (hR' : R ≤ 1) (A : ℝ → ℝ) (he : 0 < η) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ (P Q : ℂ) (S : Set C(disc,ℝ)),
      Family ω M R P Q S → Survey S A univ δ →
      ∀ F ∈ S, ∀ G ∈ S, |passMap P Q G - passMap P Q F| < η / J ω δ := by
  by_cases ha : ∀ x, A x ∈ Icc (0:ℝ) 1
  case neg =>
    exact Eventually.of_forall (fun _ _ _ _ _ hs => (ha (fun x => hs.1 x (mem_univ _))).elim)
  by_cases hA : Antitone A
  case neg =>
    unfold Antitone at hA
    push Not at hA
    obtain ⟨a,b,hab,hgt⟩ := hA
    filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.mpr hgt))] with δ hd
    intro P Q S _ hs F hF
    have h1 := (abs_le.mp (hs.2 F hF a (mem_univ _))).2
    have h2 := (abs_le.mp (hs.2 F hF b (mem_univ _))).1
    have h3 : dry (onPlane F) b ≤ dry (onPlane F) a :=
      measureReal_mono (Ici_subset_Ici.mpr hab)
    exact False.elim (by linarith [hd.2])
  have hm := one_pos.trans_le hM
  obtain ⟨r,hr,hsplit⟩ := no_two_drops hA ha
    (show 0 < η/(4*(π*M)) by positivity)
  have ht : Tendsto (J ω) (𝓝[>] 0) atTop := hw.truncated_tendsto hdiv one_pos le_rfl
  filter_upwards [eventually_small hw hdiv hR M,
    Ioo_mem_nhdsGT (show 0 < r/4 by positivity),
    Ioo_mem_nhdsGT (show 0 < (η/16)^2 by positivity),
    ht.eventually (eventually_gt_atTop (2*(π*M)/r))] with δ hd hl hδ hbig
  intro P Q S h hs F hF G hG
  have hj := J_pos_threshold hw hm hR hR' hd.2.2
  have h1 : π*M/J ω δ + 2*δ ≤ r := by
    have h2 : π*M/J ω δ ≤ r/2 := (div_le_iff₀ hj).mpr (by
      linarith [(div_lt_iff₀ hr).mp hbig])
    linarith [hl.2]
  have h2 : 4*(δ*J ω δ) < η := by
    have hh := Real.sqrt_le_iff.mpr (show 0 ≤ η/16 ∧ δ ≤ (η/16)^2 from
      ⟨by positivity,hδ.2.le⟩)
    have hsmall : δ ≤ 1 := Real.sqrt_le_one.mp (by linarith [hd.2.1])
    linarith [error_times_J hw hd.1 hsmall]
  rw [abs_lt,neg_lt,neg_sub]
  exact ⟨fixed_aux h hw hs hA hM hR' hd.1 hd.2.1 hd.2.2 hG hF hsplit h1 h2,
    fixed_aux h hw hs hA hM hR' hd.1 hd.2.1 hd.2.2 hF hG hsplit h1 h2⟩

end Water
