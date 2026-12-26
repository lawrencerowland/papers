import Detours.UnderBudget

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Jump

variable {f : Plane → ℝ} {ε : ℝ}

def escapes (μ : ℕ → Measure ℝ) (f : Plane → ℝ) :=
  ∀ i, ∀ g, Admissible g → bestPass g = 400 → law g = μ i → separateOrders f g

def losesOn (μ : ℕ → Measure ℝ) (S : ℕ → Set ℝ) (f : Plane → ℝ) :=
  ∀ i, ∀ g, Admissible g → bestPass g = 400 → law g = μ i →
    ∀ z < (400:ℝ), ∀ C > (0:ℝ), intervalLoss (S i) f g z C

theorem keep_all (_i : ℕ) : retained (Set.univ : Set ℝ) := by
  intro z hz
  rw [inter_univ]
  exact isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hz)

theorem outside_coverage {μ : ℕ → Measure ℝ} {S : ℕ → Set ℝ}
    (h : losesOn μ S f) : escapes μ f := by
  intro i g hg hp he C hc a ha
  obtain ⟨s,t,hs,hst,ht,_,h₁⟩ := h i g hg hp he (400-a) (sub_lt_self 400 ha) C hc
  obtain ⟨w,hw,hw'⟩ := exists_between hst
  refine ⟨400-w,⟨sub_pos.mpr (hw'.trans ht),by linarith⟩,?_⟩
  exact h₁.imp (fun e => e w ⟨hw,hw'⟩) (fun e => e w ⟨hw,hw'⟩)

/-- One selected set of readings per entry, arbitrary positive mass in every tail. -/
theorem under_limit (μ : ℕ → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (S : ℕ → Set ℝ) (hS : ∀ i, retained (S i))
    (B : ℝ → ℝ) (hB : Tendsto B (𝓝[>] 0) atTop)
    (hf : Admissible f) (hs : bestPass f = 400) (hx : ∀ d, ¬ crosses f 400 d)
    (he : 0 < ε) :
    ∃ h, Relabel h ∧ (∀ t, ε ≤ |t-400| → h t = t) ∧ (∀ t, |h t - t| < ε) ∧
      Admissible (h ∘ f) ∧ bestPass (h ∘ f) = 400 ∧
      (∀ t d, crosses (h ∘ f) (h t) d ↔ crosses f t d) ∧
      (∀ d, ¬ crosses (h ∘ f) 400 d) ∧
      Tendsto (fun δ => L (h ∘ f) δ / B δ) (𝓝[>] 0) (𝓝 0) ∧ losesOn μ S (h ∘ f) := by
  let r := min (ε/3) 1
  have hr : 0 < r := lt_min (by positivity) zero_lt_one
  have hb : 2*r < ε := by linarith [show r ≤ ε/3 from min_le_left _ _]
  have hc : 400-r < 400 := sub_lt_self _ hr
  obtain ⟨x,hx₀,hX,hF⟩ := old_pairs hf hc hs hx
  obtain ⟨a,ha,ho⟩ := allowance hX
  obtain ⟨b,hb₀,hu⟩ := near_enough hB x f
  obtain ⟨y,hy₀,hY,hy,hy'⟩ := inside_pairs S hS μ hc
    (fun n => min (a n) (b n)) (fun n => lt_min (ha n) (hb₀ n))
  have hh (n : ℕ) (hn : 1 ≤ n) : y (n+1) - y n ≤ a n := by
    linarith [(lt_min_iff.mp (hy n hn)).1,hY.low (n+1)]
  obtain ⟨H,hout,hsmall⟩ := label_close hX hY hr (min_le_right ..) hx₀ hy₀ (ho y hY hh)
  have hg := H.terrain hf
  have hp := H.floor hf hs
  refine ⟨_,H,fun t ht => hout t (hb.le.trans ht),fun t => (hsmall t).trans_lt hb,
    hg,hp,H.distance f,?_,?_,?_⟩
  · intro d h
    exact hx d ((H.distance f 400 d).mp (by rwa [H.pass]))
  · apply underneath hB hX hY hf hs hg hp
    · intro n d
      rw [← knot hX y hr n]
      exact H.distance ..
    intro n hn δ hd
    exact hu n δ ⟨hd.1,hd.2.trans_lt (lt_min_iff.mp (hy n hn)).2⟩
  intro i g hg' hq he' z hz C hc'
  refine misses μ S hY hg hp ?_ hy' i hg' hq he' hz hc'
  intro n
  obtain ⟨d,hd,hf'⟩ := hF n
  refine ⟨d,?_,?_⟩
  · rw [← knot hX y hr (2*n+1)]
    exact (H.distance ..).mpr hd
  rw [← knot hX y hr (2*n+2)]
  exact fun h => hf' ((H.distance ..).mp h)

theorem relabelling_on (μ : ℕ → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (S : ℕ → Set ℝ) (hS : ∀ i, retained (S i))
    (hf : Admissible f) (hs : bestPass f = 400) (hx : ∀ d, ¬ crosses f 400 d)
    (he : 0 < ε) :
    ∃ h, Relabel h ∧ (∀ t, ε ≤ |t-400| → h t = t) ∧ (∀ t, |h t - t| < ε) ∧
      Admissible (h ∘ f) ∧ bestPass (h ∘ f) = 400 ∧
      (∀ t d, crosses (h ∘ f) (h t) d ↔ crosses f t d) ∧
      (∀ d, ¬ crosses (h ∘ f) 400 d) ∧ losesOn μ S (h ∘ f) := by
  obtain ⟨h,H,ho,hd,hg,hp,hb,hn,_,ha⟩ := under_limit μ S hS
    (fun δ : ℝ => δ⁻¹) tendsto_inv_nhdsGT_zero hf hs hx he
  exact ⟨h,H,ho,hd,hg,hp,hb,hn,ha⟩

theorem relabelling (μ : ℕ → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (hf : Admissible f) (hs : bestPass f = 400) (hx : ∀ d, ¬ crosses f 400 d)
    (he : 0 < ε) :
    ∃ h, Relabel h ∧ (∀ t, ε ≤ |t-400| → h t = t) ∧ (∀ t, |h t - t| < ε) ∧
      Admissible (h ∘ f) ∧ bestPass (h ∘ f) = 400 ∧
      (∀ t d, crosses (h ∘ f) (h t) d ↔ crosses f t d) ∧
      (∀ d, ¬ crosses (h ∘ f) 400 d) ∧ escapes μ (h ∘ f) := by
  obtain ⟨h,H,ho,hd,hg,hq,hb,hn,ha⟩ := relabelling_on μ (fun _ => univ) keep_all hf hs hx he
  exact ⟨h,H,ho,hd,hg,hq,hb,hn,outside_coverage ha⟩

/-- The hypotheses hold on the original winding ridge. -/
theorem witness : Admissible (Last.raw 1) ∧ bestPass (Last.raw 1) = 400 ∧
    ∀ d, ¬ crosses (Last.raw 1) 400 d := by
  refine ⟨Last.valid 1,Last.same_pass 1,?_⟩
  intro d h
  obtain ⟨X,Y,hw,hx,_⟩ := walk_of_trip h.some
  exact Last.no_crossing one_ne_zero ⟨X,Y,hw,hx⟩

end Jump
end Detours
