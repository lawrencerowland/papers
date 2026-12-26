import Water.Strategy

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient
namespace Water
open MountainPasses

namespace Probe

/-! A lower bound against any deterministic, exact, adaptive strategy.
The required geometric input is the two possible local changes specified
by Hidden. The written construction supplies them by nested saddle bumps. -/

variable {X : Type*} {F : X → ℝ → ℝ} {s : X → ℝ} {W : ℕ → ℝ}
    {R : ℕ → Set X} {x y : X} {n k : ℕ}

/-- An allowed change around x affects only levels in an open interval. -/
def Move (F : X → ℝ → ℝ) (s : X → ℝ) (w d : ℝ) (x y : X) : Prop :=
  s y = s x + d ∧ ∀ t, w ≤ |t-s x| → F y t = F x t

/-- R k contains the terrains available after k decisions. Both children
must exist before the next query is chosen. -/
structure Hidden (R : ℕ → Set X) (F : X → ℝ → ℝ) (s : X → ℝ) (W : ℕ → ℝ) : Prop where
  pos : ∀ k, 0 < W k
  shrink : ∀ k, 3 * W (k+1) ≤ W k
  left : ∀ k, ∀ x ∈ R k, ∃ y ∈ R (k+1), Move F s (W k) (-(2*W (k+1))) x y
  right : ∀ k, ∀ x ∈ R k, ∃ y ∈ R (k+1), Move F s (W k) (2*W (k+1)) x y

theorem escape (h : Hidden R F s W) (hx : x ∈ R k) (t : ℝ) :
    ∃ y ∈ R (k+1), W (k+1) ≤ |t-s y| ∧ |s y-s x| ≤ 2*W (k+1) ∧
      ∀ u, W k ≤ |u-s x| → F y u = F x u := by
  rcases le_total (s x) t with ht|ht
  · obtain ⟨y,hy,he,ho⟩ := h.left k x hx
    refine ⟨y,hy,?_,?_,ho⟩
    · exact le_trans (by linarith [h.pos (k+1)]) (le_abs_self _)
    rw [abs_le]
    constructor <;> linarith [h.pos (k+1)]
  obtain ⟨y,hy,he,ho⟩ := h.right k x hx
  refine ⟨y,hy,?_,?_,ho⟩
  · exact le_trans (by linarith [h.pos (k+1)]) (neg_le_abs _)
  rw [abs_le]
  constructor <;> linarith [h.pos (k+1)]

theorem alternatives (h : Hidden R F s W) (p : Plan n) (k : ℕ) (hx : x ∈ R k) :
    ∃ y ∈ R (k+n+1), ∃ z ∈ R (k+n+1),
      p.agree (F y) (F z) ∧ s z - s y = 4*W (k+n+1) ∧
      ∀ t, W k ≤ |t-s x| → F y t = F x t ∧ F z t = F x t := by
  induction p generalizing k x with
  | done =>
    obtain ⟨y,hy,he,ho⟩ := h.left k x hx
    obtain ⟨z,hz,he',ho'⟩ := h.right k x hx
    exact ⟨y,hy,z,hz,trivial,by rw [he,he']; simp; ring,fun t ht => ⟨ho t ht,ho' t ht⟩⟩
  | @ask n t next ih =>
    obtain ⟨w,hw,ht,hd,ho⟩ := escape h hx t
    obtain ⟨y,hy,z,hz,ha,hs,hm⟩ := ih (F w t) (k+1) hw
    rw [show k+(n+1)+1 = k+1+n+1 by omega]
    obtain ⟨hyt,hzt⟩ := hm t ht
    refine ⟨y,hy,z,hz,?_,hs,?_⟩
    · rwa [Plan.agree,hyt,hzt,and_iff_right rfl]
    intro u hu
    have hsub : W (k+1) ≤ |u-s w| := by
      have htri := abs_sub_le u (s w) (s x)
      linarith [h.shrink k]
    obtain ⟨hu1,hu2⟩ := hm u hsub
    exact ⟨hu1.trans (ho u hu),hu2.trans (ho u hu)⟩

theorem no_resolution {S : Set X} {d : ℝ}
    (h : Hidden R F s W) (h0 : (R 0).Nonempty) (hS : R (n+1) ⊆ S)
    (hd : d < 4*W (n+1)) : ¬Resolves S F s d n := by
  rintro ⟨p,hp⟩
  obtain ⟨x,hx⟩ := h0
  obtain ⟨y,hy,z,hz,ha,hl,_⟩ := alternatives h p 0 hx
  rw [zero_add] at hy hz hl
  have h1 := (hp y (hS hy)).1
  have h2 := (hp z (hS hz)).2
  rw [p.agree_run ha] at h1
  linarith

/-- Replacing actual terrain only inside the ambiguous height window
makes the readings outside the window exactly equal. -/
theorem dry_unchanged {f g : ℂ → ℝ} {v w t : ℝ}
    (hf : ContinuousOn f disc) (hg : ContinuousOn g disc)
    (hchange : ∀ z ∈ disc, f z ≠ g z → |f z-v| < w ∧ |g z-v| < w)
    (ht : w ≤ |t-v|) : dry f t = dry g t := by
  have hset : f ⁻¹' Ici t ∩ disc = g ⁻¹' Ici t ∩ disc := by
    ext z
    simp only [mem_inter_iff,mem_preimage,mem_Ici]
    by_cases hz : z ∈ disc
    · by_cases hu : f z = g z
      · rw [hu]
      obtain ⟨hx,hy⟩ := hchange z hz hu
      rw [abs_lt] at hx hy
      rcases le_abs.mp ht with hl|hr
      · simp [show ¬t ≤ f z by linarith [hx.2],show ¬t ≤ g z by linarith [hy.2]]
      simp [show t ≤ f z by linarith [hx.1],show t ≤ g z by linarith [hy.1]]
    simp [hz]
  rw [dry,dry,Measure.real_def,Measure.real_def,law,law,
    Measure.map_apply_of_aemeasurable (measurable_height hf) measurableSet_Ici,
    Measure.map_apply_of_aemeasurable (measurable_height hg) measurableSet_Ici,
    area,Measure.smul_apply,Measure.smul_apply,Measure.restrict_apply' disc_closed.measurableSet,
    Measure.restrict_apply' disc_closed.measurableSet,hset]

end Probe
end Water
