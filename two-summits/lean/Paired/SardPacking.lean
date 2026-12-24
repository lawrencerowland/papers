import Paired.SardCurve
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.GCongr

/-! Cover a polynomial contour by few height intervals. Large oscillations
cost many points of each fine mesh. A vertical tangency accounts for each
remaining isolated band. -/
noncomputable section
open Filter Topology Set Metric
namespace Paired.Sard

variable {G f : Plane → ℝ} {n N : ℕ} {s M : ℝ}

theorem greedy (F : Set ℝ) (s : ℝ) (n : ℕ) (hs : 0 < s)
    (h : ∀ A : Finset ℝ, ↑A ⊆ F →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → s < dist x y) → A.card ≤ n) :
    ∃ A : Finset ℝ, A.card ≤ n ∧ ∀ x ∈ F, ∃ a ∈ A, dist x a ≤ s := by
  classical
  by_contra! hn
  have hi (m : ℕ) (hm : m ≤ n+1) :
      ∃ A : Finset ℝ, ↑A ⊆ F ∧ (∀ x ∈ A, ∀ y ∈ A, x ≠ y → s < dist x y) ∧ A.card = m := by
    induction m with
    | zero => exact ⟨∅,by simp⟩
    | succ m ih =>
      obtain ⟨A,hA,hP,ha⟩ := ih (by omega)
      obtain ⟨z,hz,hz'⟩ := hn A (by omega)
      by_cases hzA : z ∈ A
      · exact ((hz' z hzA).not_ge (by rw [dist_self];exact hs.le)).elim
      refine ⟨insert z A,?_,?_,by simp [hzA,ha]⟩
      · simpa only [Finset.coe_insert] using (insert_subset hz hA)
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl|hax <;> rcases Finset.mem_insert.mp hy with rfl|hay
      · exact (hxy rfl).elim
      · exact hz' _ hay
      · rw [dist_comm]; exact hz' _ hax
      exact hP _ hax _ hay hxy
  obtain ⟨A,hA,hP,ha⟩ := hi (n+1) le_rfl
  have := h A hA hP
  omega

theorem sample_dist (hs : 0 < s) (hN : 0 < N) {i j : ℕ}
    (h : |(i:ℝ) * s/N - (j:ℝ) * s/N| ≤ s / (4*N) + s / (4*N)) : i = j := by
  have hn : 0 < (N:ℝ) := by positivity
  have ⟨l,r⟩ := abs_le.mp h
  field_simp at l r
  rcases lt_trichotomy i j with h'|h'|h'
  · have hh : (i:ℝ)+1 ≤ j := by exact_mod_cast h'
    nlinarith
  · exact h'
  have hh : (j:ℝ)+1 ≤ i := by exact_mod_cast h'
  nlinarith

theorem pack (F : Set ℝ) (hs : 0 < s) (hN : 0 < N) (v : Finset ℝ)
    (hv : v.card ≤ N*n)
    (hh : ∀ x ∈ F, ∀ r ∈ Icc 0 s, ∃ y ∈ v, |dist x y - r| ≤ s / (4*N)) :
    ∃ A : Finset ℝ, A.card ≤ n ∧ ∀ x ∈ F, ∃ a ∈ A, dist x a ≤ 3*s := by
  apply greedy F _ _ (by positivity)
  intro A hA hp
  have hn : 0 < (N:ℝ) := by positivity
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  let D := A ×ˢ Finset.range N
  have he (z : ℝ × ℕ) (hz : z ∈ D) :
      ∃ y ∈ v, |dist z.1 y - (z.2:ℝ)*s/N| ≤ s / (4*N) := by
    obtain ⟨hz₁,hz₂⟩ := Finset.mem_product.mp hz
    apply hh _ (hA hz₁) _ ⟨by positivity,?_⟩
    have hl : (z.2:ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.mp hz₂).le
    rw [div_le_iff₀ hn,mul_comm s]
    exact mul_le_mul_of_nonneg_right hl hs.le
  choose! b hb hd using he
  have h1 : s / (4*(N:ℝ)) ≤ s/4 := div_le_div_of_nonneg_left hs.le
    (by norm_num) (by linarith)
  have hl (z : ℝ × ℕ) (hz : z ∈ D) : dist z.1 (b z) ≤ s + s/4 := by
    have hx : (z.2:ℝ)*s/N ≤ s := by
      have hy : (z.2:ℝ) ≤ N := by exact_mod_cast
        (Finset.mem_range.mp (Finset.mem_product.mp hz).2).le
      rw [div_le_iff₀ hn,mul_comm s]
      exact mul_le_mul_of_nonneg_right hy hs.le
    linarith [(abs_le.mp (hd z hz)).2]
  have hi : Set.InjOn b D := by
    intro z hz w hw heq
    have he' : b z = b w := heq
    have hx : z.1 = w.1 := by
      by_contra hnz
      have hu := hp _ (Finset.mem_product.mp hz).1 _ (Finset.mem_product.mp hw).1 hnz
      have hm := dist_triangle_right z.1 w.1 (b z)
      rw [he'] at hm
      have hh' := hl _ hz
      rw [he'] at hh'
      linarith [hl _ hw]
    apply Prod.ext hx
    have hq := abs_le.mp (hd z hz)
    rw [hx,he'] at hq
    have hr := abs_le.mp (hd w hw)
    apply sample_dist hs hN
    rw [abs_le]
    constructor <;> linarith
  have ht := (Finset.card_le_card_of_injOn b (show MapsTo b D v from hb) hi).trans hv
  rw [show D = A ×ˢ Finset.range N from rfl,Finset.card_product,Finset.card_range,mul_comm N] at ht
  exact Nat.le_of_mul_le_mul_right ht hN

/-- Sampling a mesh fine enough for the gradient bound to apply. -/
theorem Curve.cover (h : Curve G n) (hf : ContinuousOn f frame)
    (hs : 0 < s)
    (hl : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ contour G, ∀ q ∈ contour G,
      dist p q < δ → dist (f p) (f q) ≤ (s/16) * dist p q) :
    ∃ A : Finset ℝ, A.card ≤ 6*n ∧ ∀ p ∈ contour G, ∃ a ∈ A, dist (f p) a ≤ 3*s := by
  obtain ⟨E,hE,he⟩ := h.bands hf
  let F := {x : ℝ | ∃ p ∈ contour G, x = f p ∧ ∀ e ∈ E, s < dist (f e) x}
  obtain ⟨δ,hδ,hc⟩ := hl
  obtain ⟨N,hN⟩ := exists_nat_gt (4/δ)
  have hn : (0:ℝ) < N := lt_trans (by positivity) hN
  have hm : 0 < N := by exact_mod_cast hn
  have hN' : 4/(N:ℝ) < δ := (div_lt_iff₀ hn).mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hN)
  obtain ⟨T,hT,ht⟩ := h.net hm
  have ht' : (T.image f).card ≤ N*(5*n) :=
    Finset.card_image_le.trans (hT.trans (le_of_eq (by ring)))
  have hh (x : ℝ) (hx : x ∈ F) (r : ℝ) (hr : r ∈ Icc 0 s) :
      ∃ y ∈ T.image f, |dist x y - r| ≤ s / (4*N) := by
    obtain ⟨p,hp,rfl,hp'⟩ := hx
    obtain ⟨q,hq,hrq⟩ := he p hp r hr.1 (fun e he' => hr.2.trans_lt (hp' e he'))
    obtain ⟨z,hz,hz',hd⟩ := ht _ hq
    refine ⟨_,Finset.mem_image_of_mem f hz,?_⟩
    rw [← hrq,dist_comm (f q),dist_comm (f p) (f z),dist_comm (f p) (f q)]
    apply (abs_dist_sub_le _ _ _).trans
    rw [dist_comm (f z)]
    apply (hc q hq z hz' (hd.trans_lt hN')).trans
    exact (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ s/16)).trans (le_of_eq (by ring))
  obtain ⟨A,hA,ha⟩ := pack F hs hm _ ht' hh
  refine ⟨A ∪ E.image f,?_,?_⟩
  · exact (Finset.card_union_le _ _).trans (by
      have : (E.image f).card ≤ n := Finset.card_image_le.trans hE
      omega)
  intro p hp
  by_cases hq : ∀ e ∈ E, s < dist (f e) (f p)
  · obtain ⟨a,ha,hh⟩ := ha (f p) ⟨p,hp,rfl,hq⟩
    exact ⟨a,Finset.mem_union_left _ ha,hh⟩
  push Not at hq
  obtain ⟨e,he,he'⟩ := hq
  exact ⟨_,Finset.mem_union_right _ (Finset.mem_image_of_mem f he),by rw [dist_comm];linarith⟩

theorem Curve.reach (h : Curve G n) {p : Plane} (hp : p ∈ frame) (hp' : G p < 0) :
    ∃ q ∈ contour G, ∃ K : Set Plane, Convex ℝ K ∧ p ∈ K ∧ q ∈ K ∧
      K ⊆ frame ∧ (∀ z ∈ K, G z ≤ 0) ∧ dist p q ≤ 4 := by
  let u := fun x : ℝ => G (x,p.2)
  have hu : Continuous u := h.cont.comp (continuous_id.prodMk continuous_const)
  have hu' : u p.1 < 0 := hp'
  have hb : 0 < u 2 := h.edge _ ⟨⟨by norm_num,hp.1.2⟩,le_rfl,hp.2.2⟩ (fun h => lt_irrefl _ h.1.2)
  have hI : p.1 ≤ 2 := hp.2.1
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc hI hu.continuousOn
    (show (0:ℝ) ∈ Icc (u p.1) (u 2) from ⟨hu'.le,hb.le⟩)
  obtain ⟨a,⟨ha,he⟩,hm⟩ := (isCompact_Icc.inter_right (isClosed_eq hu (continuous_const (y := 0)))
    ).exists_isMinOn (s := Icc p.1 (2:ℝ) ∩ {t | u t = 0}) ⟨x,hx,hx'⟩ continuous_id.continuousOn
  change u a = 0 at he
  refine ⟨(a,p.2),⟨⟨⟨le_trans hp.1.1 ha.1,hp.1.2⟩,ha.2,hp.2.2⟩,he⟩,
    Icc p.1 a ×ˢ {p.2},(convex_Icc ..).prod (convex_singleton _),
    ⟨left_mem_Icc.mpr ha.1,rfl⟩,⟨right_mem_Icc.mpr ha.1,rfl⟩,?_,?_,?_⟩
  · rintro ⟨s,t⟩ ⟨hs,ht⟩
    change t = p.2 at ht
    subst t
    exact ⟨⟨le_trans hp.1.1 hs.1,hp.1.2⟩,hs.2.trans ha.2,hp.2.2⟩
  · rintro ⟨s,t⟩ ⟨hs,ht⟩
    change t = p.2 at ht
    subst t
    change u s ≤ 0
    by_contra! hpos
    obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc hs.1 hu.continuousOn
      (show (0:ℝ) ∈ Icc (u p.1) (u s) from ⟨hu'.le,hpos.le⟩)
    have hw'' : a ≤ w := hm (a := w) ⟨⟨hw.1,hw.2.trans (hs.2.trans ha.2)⟩,hw'⟩
    have hs' : s = a := le_antisymm hs.2 (hw''.trans hw.2)
    exact hpos.ne' (hs'.symm ▸ he)
  simp only [Prod.dist_eq,dist_self,Real.dist_eq,max_le_iff,abs_le]
  have hj : -2 ≤ p.1 := hp.1.1
  exact ⟨⟨by linarith [ha.2],by linarith [ha.1]⟩,by norm_num⟩

theorem gradient_close (hf : ∀ p ∈ frame, DifferentiableAt ℝ f p)
    (hc : ContinuousOn (fderiv ℝ f) frame)
    (hM : 0 < M) (hb : ∀ p ∈ frame, G p ≤ 0 → ‖fderiv ℝ f p‖ ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ contour G, ∀ q ∈ contour G,
      dist p q < δ → dist (f p) (f q) ≤ (32*M/16)*dist p q := by
  obtain ⟨δ,hδ,ht⟩ := Metric.uniformContinuousOn_iff.mp
    (frame_compact.uniformContinuousOn_of_continuous hc) M hM
  refine ⟨δ,hδ,?_⟩
  intro p hp q hq hd
  rw [dist_eq_norm,dist_eq_norm]
  have hK := frame_convex.inter (convex_ball p δ)
  apply hK.norm_image_sub_le_of_norm_fderiv_le (fun x hx => hf x hx.1) _
    ⟨hq.1,mem_ball.mpr (by rw [dist_comm];exact hd)⟩ ⟨hp.1,mem_ball_self hδ⟩
  intro x hx
  have hh := ht x hx.1 p hp.1 (mem_ball.mp hx.2)
  rw [dist_eq_norm] at hh
  linarith [hb _ hp.1 (le_of_eq hp.2),norm_le_norm_sub_add (fderiv ℝ f x) (fderiv ℝ f p)]

theorem Curve.valleys (h : Curve G n)
    (hf : ∀ p ∈ frame, DifferentiableAt ℝ f p)
    (hc : ContinuousOn (fderiv ℝ f) frame)
    (hM : 0 < M) (hb : ∀ p ∈ frame, G p ≤ 0 → ‖fderiv ℝ f p‖ ≤ M) :
    ∃ A : Finset ℝ, A.card ≤ 6*n ∧ ∀ p ∈ frame, G p < 0 →
      ∃ a ∈ A, dist (f p) a ≤ 100*M := by
  obtain ⟨A,hA,ha⟩ := h.cover (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (by positivity) (gradient_close hf hc hM hb)
  refine ⟨A,hA,?_⟩
  intro p hp hp'
  obtain ⟨q,hq,K,hK,h1,h2,h3,h4,h5⟩ := h.reach hp hp'
  obtain ⟨a,hat,ha'⟩ := ha _ hq
  refine ⟨a,hat,(dist_triangle _ (f q) _).trans ?_⟩
  have hd : dist (f p) (f q) ≤ M * dist p q := by
    rw [dist_eq_norm,dist_eq_norm]
    exact hK.norm_image_sub_le_of_norm_fderiv_le (fun x hx => hf _ (h3 hx))
      (fun x hx => hb _ (h3 hx) (h4 x hx)) h2 h1
  linarith [mul_le_mul_of_nonneg_left h5 hM.le]

end Paired.Sard
