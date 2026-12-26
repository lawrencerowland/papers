import MountainPasses.Family

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient
namespace Water
open MountainPasses

/-! Both sides of an interior contact survive on the same circles.
The two sides need not be open and the closed upper level may be wild. -/

variable {f : ℂ → ℝ} {P Q x : ℂ} {s r R : ℝ}

/-- The same disc of testing radii is available at every possible pass contact. -/
def Room (f : ℂ → ℝ) (P Q : ℂ) (s R : ℝ) : Prop :=
  ∀ x ∈ inside, f x = s → fderiv ℝ f x = 0 →
    ball x R ⊆ inside ∧ R ≤ dist P x ∧ R ≤ dist Q x

def Sides (f : ℂ → ℝ) (P x : ℂ) (s r : ℝ) : Prop :=
  (sphere x r ∩ upper f s P).Nonempty ∧ (sphere x r ∩ other f s P).Nonempty

theorem two_sides (hf : ContinuousOn f disc) (hc : ContDiffOn ℝ 1 f inside)
    (h : InteriorPass f P Q s) :
    ∃ x ∈ inside, f x = s ∧ fderiv ℝ f x = 0 ∧
      ∀ r : ℝ, 0 < r → r < dist P x → r < dist Q x → Sides f P x s r := by
  have hP : P ∈ above f s := ⟨inside_subset h.left,h.left_lt⟩
  have hp : P ∈ upper f s P := mem_pathComponentIn_self hP
  have hQ : Q ∉ closure (upper f s P) := by
    intro hq
    obtain ⟨u,hu,hs⟩ := upper_local hf hq h.right_lt
    exact h.not_joined hf (hs ⟨mem_ball_self hu,inside_subset h.right⟩)
  have hq : Q ∈ other f s P :=
    subset_closure ⟨⟨inside_subset h.right,h.right_lt.le⟩,hQ⟩
  have ha : IsCompact (closure (upper f s P)) :=
    disc_compact.of_isClosed_subset isClosed_closure
      (closure_minimal (fun _ hz => (upper_subset hz).1) disc_closed)
  have hcover : high f s ⊆ closure (upper f s P) ∪ other f s P := by
    intro z hz
    by_cases hzu : z ∈ closure (upper f s P)
    · exact Or.inl hzu
    exact Or.inr (subset_closure ⟨hz,hzu⟩)
  obtain ⟨x,⟨hxa,hxb⟩,hxrad⟩ := h.crossing hf ha isClosed_closure (subset_closure hp) hq hcover
  have hxs := common_level hf hxa hxb
  have hxi : x ∈ inside := by
    have hxD := (other_subset hf hxb).1
    exact mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp hxD)
      (fun he => h.boundary ⟨x,mem_sphere.mpr he,hxs⟩))
  refine ⟨x,hxi,hxs,contact_critical hc hxi hxs hxa hxb,?_⟩
  intro r hr hrP hrQ
  obtain ⟨y,hyu,hyx⟩ := Metric.mem_closure_iff.mp hxa r hr
  have hconn : IsPreconnected (upper f s P) :=
    (isPathConnected_pathComponentIn hP).isConnected.2
  obtain ⟨w,hwu,hwr⟩ := hconn.intermediate_value hyu hp
    (f := fun v => dist v x) (continuous_id.dist continuous_const).continuousOn
    (show r ∈ Icc (dist y x) (dist P x) from ⟨(dist_comm y x).trans_le hyx.le,hrP.le⟩)
  exact ⟨⟨w,mem_sphere.mpr hwr,hwu⟩,hxrad r hr hrQ⟩

theorem room_of_margin (h : InteriorPass f P Q s)
    {H : ℝ} (hH : 0 < H) (hf : ∀ x ∈ disc, ∀ y ∈ disc, |f x - f y| ≤ H * dist x y)
    (hp : H * R ≤ f P - s) (hq : H * R ≤ f Q - s)
    (he : ∀ z ∈ sphere (0:ℂ) 1, H * R ≤ |f z - s|) :
    Room f P Q s R := by
  intro x hx hxs _
  have hl (z : ℂ) (hz : z ∈ disc) (hd : H * R ≤ |f z - s|) : R ≤ dist z x := by
    rw [← hxs] at hd
    exact le_of_mul_le_mul_left (hd.trans (hf z hz x (inside_subset hx))) hH
  refine ⟨?_,hl P (inside_subset h.left) (hp.trans (le_abs_self _)),
    hl Q (inside_subset h.right) (hq.trans (le_abs_self _))⟩
  intro y hy
  by_contra hn
  have hxy := mem_ball.mp hy
  have hx' : x ∈ ball x R := mem_ball_self (dist_nonneg.trans_lt hxy)
  obtain ⟨z,hz,heq⟩ := (convex_ball x R).isPreconnected.intermediate_value hx' hy
    (f := fun u => dist u 0) (continuous_id.dist continuous_const).continuousOn
    (show (1:ℝ) ∈ Icc (dist x 0) (dist y 0) from
      ⟨(mem_ball.mp hx).le,le_of_not_gt (fun h' => hn (mem_ball.mpr h'))⟩)
  exact (mem_ball.mp hz).not_ge (hl z (mem_closedBall.mpr heq.le) (he _ (mem_sphere.mpr heq)))

theorem cont_point (x : ℂ) (r : ℝ) : Continuous (point x r) :=
  (point_continuous x).comp (continuous_const.prodMk continuous_id)

def vel (x : ℂ) (r t : ℝ) := (point x r t - x) * Complex.I

theorem hasDeriv_point (x : ℂ) (r t : ℝ) : HasDerivAt (point x r) (vel x r t) t := by
  have hd := ((((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).cexp).const_mul
    (r : ℂ)).const_add x
  simpa only [vel,point,add_sub_cancel_left,Complex.ofReal_one,one_mul,mul_assoc] using hd

theorem circle_deriv (hc : ContDiffOn ℝ 1 f inside) (hr : 0 < r)
    (hi : sphere x r ⊆ inside) (t : ℝ) :
    HasDerivAt (f ∘ point x r) (fderiv ℝ f (point x r t) (vel x r t)) t :=
  ((hc.differentiableOn le_rfl).differentiableAt
    (inside_open.mem_nhds (hi (point_mem x hr.le t)))).hasFDerivAt.comp_hasDerivAt
      (f := point x r) t (hasDeriv_point x r t)

theorem level_exists (hs : Sides f P x s r)
    (hf : ContinuousOn f disc) (hr : 0 < r) (hi : sphere x r ⊆ inside) :
    ∃ y ∈ sphere x r, f y = s := by
  obtain ⟨⟨w,hw,hwu⟩,z,hz,hzb⟩ := hs
  have hc : IsPathConnected (sphere x r) :=
    isPathConnected_sphere (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) x hr.le
  have hd := hi.trans inside_subset
  by_contra hn
  have hh : sphere x r ⊆ above f s := by
    intro v hv
    refine ⟨hd hv,lt_of_not_ge ?_⟩
    intro hle
    exact hn (hc.isConnected.2.intermediate_value hv hw (hf.mono hd)
      ⟨hle,(upper_subset hwu).2.le⟩)
  have hzu : z ∈ upper f s P := JoinedIn.trans hwu ((hc.joinedIn w hw z hz).mono hh)
  exact hn ⟨z,hz,common_level hf (subset_closure hzu) hzb⟩

/-- If the level has only transverse intersections, both sides attain a
strictly higher value, on distinct open components. -/
theorem separated_angles (hs : Sides f P x s r)
    (hf : ContinuousOn f disc) (hc : ContDiffOn ℝ 1 f inside)
    (hr : 0 < r) (hi : sphere x r ⊆ inside)
    (ht : ∀ t, f (point x r t) = s → deriv (f ∘ point x r) t ≠ 0) :
    ∃ a b : ℝ, a < b ∧ b < a + 2 * π ∧ point x r a ∈ upper f s P ∧
      s < f (point x r b) ∧ point x r b ∉ upper f s P := by
  obtain ⟨⟨w,hw,hwu⟩,z,hz,hzb⟩ := hs
  obtain ⟨a,rfl⟩ := point_surj hw
  obtain ⟨v,hv⟩ := point_surj hz
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico (show 0 < 2 * π by positivity) v a
  let b := v - n • (2 * π)
  have hb : point x r b = z := ((point_periodic x r).sub_zsmul_eq n).trans hv
  have hnz : z ∉ closure (upper f s P) := by
    intro h
    have hz' := common_level hf h hzb
    have hd := contact_critical hc (hi hz) hz' h hzb
    apply ht b (hb ▸ hz')
    rw [(circle_deriv hc hr hi b).deriv,hb,hd]
    rfl
  have hab : a < b := lt_of_le_of_ne hn.1 (by
    intro he
    apply hnz
    rw [← hb,← he]
    exact subset_closure hwu)
  rcases (other_subset hf hzb).2.eq_or_lt with he | hp
  · by_contra hno
    have hlocal : IsLocalMax (f ∘ point x r) b := by
      have hcomp := ((cont_point x r).continuousAt (x := b)).preimage_mem_nhds
        (isClosed_closure.isOpen_compl.mem_nhds
          (show point x r b ∈ (closure (upper f s P))ᶜ by rwa [hb]))
      filter_upwards [Ioo_mem_nhds hab hn.2,hcomp] with t ht' hn'
      change f (point x r t) ≤ f (point x r b)
      rw [hb,← he]
      exact le_of_not_gt (fun hg => hno ⟨a,t,ht'.1,ht'.2,hwu,hg,
        fun hu => hn' (subset_closure hu)⟩)
    exact ht b (hb ▸ he.symm) hlocal.deriv_eq_zero
  exact ⟨a,b,hab,hn.2,hwu,hb ▸ hp,fun hu => hnz (hb ▸ subset_closure hu)⟩

private theorem low_between (hr : 0 < r) (hi : sphere x r ⊆ inside)
    (ht : ∀ t, f (point x r t) = s → deriv (f ∘ point x r) t ≠ 0)
    {a b : ℝ} (hab : a < b) (ha : s < f (point x r a)) (hb : s < f (point x r b))
    (hn : ¬JoinedIn (above f s) (point x r a) (point x r b)) :
    ∃ t ∈ Ioo a b, f (point x r t) < s := by
  by_contra! hno
  have hp := ((convex_Icc (𝕜 := ℝ) a b).isPathConnected
    ⟨a,left_mem_Icc.mpr hab.le⟩).image (cont_point x r)
  apply hn
  refine (hp.joinedIn _ (mem_image_of_mem _ (left_mem_Icc.mpr hab.le))
    _ (mem_image_of_mem _ (right_mem_Icc.mpr hab.le))).mono ?_
  rintro _ ⟨t,ht',rfl⟩
  refine ⟨inside_subset (hi (point_mem x hr.le t)),?_⟩
  rcases ht'.1.eq_or_lt with h | h
  · rwa [← h]
  rcases ht'.2.eq_or_lt with h' | h'
  · rwa [h']
  exact lt_of_le_of_ne (hno t ⟨h,h'⟩) (by
    intro he
    apply ht t he.symm
    have hlocal : IsLocalMin (f ∘ point x r) t := by
      filter_upwards [Ioo_mem_nhds h h'] with v hv
      exact he.ge.trans (hno v hv)
    exact hlocal.deriv_eq_zero)

private theorem between_levels {g : ℝ → ℝ} (hg : Continuous g)
    {a b : ℝ} (hab : a < b) (hs : s ∈ Ioo (g a) (g b) ∨ s ∈ Ioo (g b) (g a)) :
    ∃ t ∈ Ioo a b, g t = s := by
  have hmem : s ∈ g '' Icc a b := hs.elim
    (fun h => intermediate_value_Icc hab.le hg.continuousOn (Ioo_subset_Icc_self h))
    (fun h => intermediate_value_Icc' hab.le hg.continuousOn (Ioo_subset_Icc_self h))
  obtain ⟨t,ht,he⟩ := hmem
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,he⟩
  · rintro rfl
    exact hs.elim (fun h => h.1.ne he) (fun h => h.2.ne he.symm)
  · rintro rfl
    exact hs.elim (fun h => h.2.ne he.symm) (fun h => h.1.ne he)

/-- A full turn contains four different level points whenever all
intersections are transverse. -/
theorem four_level_points (hs : Sides f P x s r)
    (hf : ContinuousOn f disc) (hc : ContDiffOn ℝ 1 f inside)
    (hr : 0 < r) (hi : sphere x r ⊆ inside)
    (ht : ∀ t, f (point x r t) = s → deriv (f ∘ point x r) t ≠ 0) :
    ∃ u v w z : ℝ, u < v ∧ v < w ∧ w < z ∧ z < u + 2 * π ∧
      f (point x r u) = s ∧ f (point x r v) = s ∧
      f (point x r w) = s ∧ f (point x r z) = s := by
  obtain ⟨a,b,hab,hba,hu,hb,hn⟩ := separated_angles hs hf hc hr hi ht
  have ha := (upper_subset hu).2
  have ha' : s < f (point x r (a + 2 * π)) := by rwa [point_periodic x r a]
  obtain ⟨j,hj,hj'⟩ := low_between hr hi ht hab ha hb
    (fun h => hn (JoinedIn.trans hu h))
  obtain ⟨k,hk,hk'⟩ := low_between hr hi ht hba hb ha' (by
    rw [point_periodic x r a]
    exact fun h => hn (JoinedIn.trans hu h.symm))
  have hg : Continuous (f ∘ point x r) :=
    continuous_iff_continuousAt.mpr fun t => (circle_deriv hc hr hi t).continuousAt
  obtain ⟨u,hui,hue⟩ := between_levels hg hj.1 (s := s) (Or.inr ⟨hj',ha⟩)
  obtain ⟨v,hvi,hve⟩ := between_levels hg hj.2 (s := s) (Or.inl ⟨hj',hb⟩)
  obtain ⟨w,hwi,hwe⟩ := between_levels hg hk.1 (s := s) (Or.inr ⟨hk',hb⟩)
  obtain ⟨z,hzi,hze⟩ := between_levels hg hk.2 (s := s) (Or.inl ⟨hk',ha'⟩)
  exact ⟨u,v,w,z,hui.2.trans hvi.1,hvi.2.trans hwi.1,hwi.2.trans hzi.1,
    hzi.2.trans (add_lt_add_right hui.1 _),hue,hve,hwe,hze⟩

end Water
