import Missing.Control

/-! The prescribed-radius version of the circle lemma. The separation and
intermediate-value steps specialise MountainPasses/Crossing.lean. We retain
the radius fixed in advance rather than choosing it after the contact. -/

noncomputable section
open Filter MeasureTheory Set Topology Metric MountainPasses
open scoped ContDiff Real ENNReal
namespace Missing
open Paired Paired.Sard

private theorem fixed_contact {f : ℂ → ℝ} {P Q : ℂ} {s R : ℝ}
    (h : InteriorPass f P Q s) (hf : ContinuousOn f disc) (hs : ContDiff ℝ ∞ f)
    (hr : 0 < R) (hu : ∀ x, f x = s → ball x R ⊆ inside ∧ P ∉ ball x R ∧ Q ∉ ball x R) :
    ∃ x, f x = s ∧ fderiv ℝ f x = 0 ∧ ball x R ⊆ inside ∧
      ∀ r : ℝ, 0 < r → r < R → ∃ y ∈ sphere x r, f y = s := by
  classical
  have hP : P ∈ above f s := ⟨inside_subset h.left, h.left_lt⟩
  have hp : P ∈ upper f s P := mem_pathComponentIn_self hP
  have hQ : Q ∉ closure (upper f s P) := by
    intro hq
    obtain ⟨r, hr, hs⟩ := upper_local hf hq h.right_lt
    exact h.not_joined hf (hs ⟨mem_ball_self hr, inside_subset h.right⟩)
  have hq : Q ∈ other f s P :=
    subset_closure ⟨⟨inside_subset h.right, h.right_lt.le⟩, hQ⟩
  have ha : IsCompact (closure (upper f s P)) :=
    disc_compact.of_isClosed_subset isClosed_closure
      (closure_minimal (fun z hz => (upper_subset hz).1) disc_closed)
  have hcover : high f s ⊆ closure (upper f s P) ∪ other f s P := by
    intro z hz
    by_cases hzu : z ∈ closure (upper f s P)
    · exact Or.inl hzu
    exact Or.inr (subset_closure ⟨hz,hzu⟩)
  obtain ⟨x,⟨hxa,hxb⟩,hxrad⟩ := h.crossing hf ha isClosed_closure (subset_closure hp) hq hcover
  have hxs := common_level hf hxa hxb
  obtain ⟨hRsub,hpR,hqR⟩ := hu x hxs
  have hxi := hRsub (mem_ball_self hr)
  have hc := contact_critical (hs.of_le (m := 1) (by simp)).contDiffOn hxi hxs hxa hxb
  refine ⟨x,hxs,hc,hRsub,?_⟩
  intro r hr hrR
  have hrP : r < dist P x := hrR.trans_le (le_of_not_gt (mt mem_ball.mpr hpR))
  have hrQ : r < dist Q x := hrR.trans_le (le_of_not_gt (mt mem_ball.mpr hqR))
  obtain ⟨z,hzr,hzb⟩ := hxrad r hr hrQ
  obtain ⟨y,hyu,hyx⟩ := Metric.mem_closure_iff.mp hxa r hr
  have hconn : IsPreconnected (upper f s P) :=
    (isPathConnected_pathComponentIn hP).isConnected.2
  obtain ⟨w,hwu,hwr⟩ := hconn.intermediate_value hyu hp
    (f := fun v => dist v x) (continuous_id.dist continuous_const).continuousOn
    (show r ∈ Icc (dist y x) (dist P x) from ⟨(dist_comm y x).trans_le hyx.le,hrP.le⟩)
  have hw : w ∈ sphere x r := mem_sphere.mpr hwr
  have hd : sphere x r ⊆ disc := (sphere_subset_ball hrR).trans (hRsub.trans inside_subset)
  have hc : IsPathConnected (sphere x r) :=
    isPathConnected_sphere (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) x hr.le
  by_contra hn
  have hs : sphere x r ⊆ above f s := by
    intro v hv
    refine ⟨hd hv, lt_of_not_ge ?_⟩
    intro hle
    exact hn (hc.isConnected.2.intermediate_value hv hw (hf.mono hd)
      ⟨hle,(upper_subset hwu).2.le⟩)
  have hzu : z ∈ upper f s P := JoinedIn.trans hwu ((hc.joinedIn w hw z hzr).mono hs)

  exact hn ⟨z,hzr,common_level hf (subset_closure hzu) hzb⟩

theorem common_contact {d K : ℝ} (hd : 0 < d) (hK : 0 < K) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ ∀ (f : Plane → ℝ), Admissible f → bounded f K →
      ∀ s : ℝ, 2*d ≤ s → s ≤ 800-d → bestPass f = s →
      ∃ x, lifted s f x = s ∧ fderiv ℝ (lifted s f) x = 0 ∧ ball x R ⊆ inside ∧
        (∀ z ∈ ball x R, s/2 < lifted s f z) ∧
        ∀ r : ℝ, 0 < r → r < R → ∃ y ∈ sphere x r, lifted s f y = s := by
  obtain ⟨R,hR,hR',hu⟩ := high_radius hd hK
  refine ⟨R,hR,hR',?_⟩
  intro f h hb s h₁ h₂ he
  have hi : s ∈ Ioo (0:ℝ) 800 := he ▸ pass_inside h
  have hc := (lifted_smooth h hi.1).continuous
  have hv : lifted s f nearPeak = 800 := by
    rw [lifted,nearPeak,restore,trim_high hi.1 (by norm_num [frame,Prod.le_def])
      (by rw [h.left];linarith [hi.2]),h.left]
  have hw : lifted s f farPeak = 800 := by
    rw [lifted,farPeak,restore,trim_high hi.1 (by norm_num [frame,Prod.le_def])
      (by rw [h.right];linarith [hi.2]),h.right]
  have ht (x : ℂ) (hx : lifted s f x = s) :
      ball x R ⊆ inside ∧ nearPeak ∉ ball x R ∧ farPeak ∉ ball x R := by
    have hq := hu f h hb s h₁ h₂ x hx
    refine ⟨?_,fun hm => (hq _ hm).2.ne hv,fun hm => (hq _ hm).2.ne hw⟩
    intro z hz
    have hl := shrink_in (lifted_above h ((half_pos hi.1).trans (hq z hz).1)).1
    rwa [restore'] at hl
  obtain ⟨x,hx,hz,hi',hr⟩ := fixed_contact (lifted_pass h he) hc.continuousOn
    (lifted_smooth h hi.1) hR ht
  exact ⟨x,hx,hz,hi',fun z hq => (hu f h hb s h₁ h₂ x hx z hq).1,hr⟩

end Missing
