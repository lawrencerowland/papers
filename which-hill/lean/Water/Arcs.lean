import Water.Contact

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient
namespace Water
open MountainPasses

/-! A stationary point close to a level gives one long arc. Otherwise
there are four disjoint short arcs, including across the angular cut. -/

variable {g : ℝ → ℝ} {s d W ε a b u v w z : ℝ}

private theorem disjoint_arc (h : a + 2 * d ≤ b) :
    Disjoint (ball a d) (ball b d) := by
  rw [Real.ball_eq_Ioo,Real.ball_eq_Ioo,Set.disjoint_left]
  exact fun t ht ht' => by linarith [ht.2,ht'.1]

private theorem four_arcs (hd : 0 < d) (hu : u + 2*d ≤ v) (hv : v + 2*d ≤ w)
    (hw : w + 2*d ≤ z) (hz : z + 2*d ≤ u + 2*π) :
    ∃ c : ℝ, ∃ S : Set ℝ, MeasurableSet S ∧ volume S = ENNReal.ofReal (8*d) ∧
      S ⊆ Ioo (c - π) (c + π) ∧ ∀ t ∈ S, t ∈ ball u d ∨
        t ∈ ball v d ∨ t ∈ ball w d ∨ t ∈ ball z d := by
  have h1 : Disjoint (ball u d) (ball v d) := disjoint_arc hu
  have h2 : Disjoint (ball u d ∪ ball v d) (ball w d) :=
    disjoint_union_left.mpr ⟨disjoint_arc (by linarith),disjoint_arc hv⟩
  have h3 : Disjoint (ball u d ∪ ball v d ∪ ball w d) (ball z d) :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨disjoint_arc (by linarith),disjoint_arc (by linarith)⟩,disjoint_arc hw⟩
  refine ⟨u-d+π,ball u d ∪ ball v d ∪ ball w d ∪ ball z d,
    ((measurableSet_ball.union measurableSet_ball).union measurableSet_ball).union
      measurableSet_ball,?_,?_,?_⟩
  · rw [measure_union h3 measurableSet_ball, measure_union h2 measurableSet_ball,
      measure_union h1 measurableSet_ball]
    simp only [Real.volume_ball]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  · simp only [Real.ball_eq_Ioo]
    rintro t (((ht|ht)|ht)|ht) <;> constructor <;> linarith [ht.1,ht.2]
  · simp only [mem_union,or_assoc]
    exact fun _ ht => ht

def NearFlat (g : ℝ → ℝ) (s d : ℝ) : Prop :=
  ∃ a b : ℝ, g a = s ∧ |b-a| ≤ 2*d ∧ deriv g b = 0

theorem separated (hg : Continuous g) (hn : ¬NearFlat g s d) (ha : g a = s)
    (hb : g b = s) (hab : a < b) : a + 2*d ≤ b := by
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_zero hab hg.continuousOn (ha.trans hb.symm)
  by_contra! h
  apply hn
  refine ⟨a,t,ha,?_,he⟩
  rw [abs_of_pos (sub_pos.mpr ht.1)]
  linarith [ht.2]

theorem long_arc (hd : 0 < d) (hε : W * d = ε) (hW : 0 < W)
    (hg : Differentiable ℝ g)
    (hc : ∀ a b, |b-a| ≤ 6*d → |deriv g b - deriv g a| ≤ W/4)
    (ha : g a = s) (hab : |b-a| ≤ 2*d) (hb : deriv g b = 0) :
    ∀ t ∈ ball a (4*d), |g t - s| < ε := by
  intro t ht
  have hbound (v : ℝ) (hv : v ∈ ball a (4*d)) : ‖deriv g v‖ ≤ W/4 := by
    rw [Real.norm_eq_abs,← sub_zero (deriv g v),← hb]
    apply hc
    have ht' := dist_triangle v a b
    rw [dist_comm a b,Real.dist_eq,Real.dist_eq,Real.dist_eq] at ht'
    rw [mem_ball,Real.dist_eq] at hv
    linarith
  have hv := (convex_ball a (4*d)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hg t) hbound (mem_ball_self (by positivity)) ht
  rw [mem_ball, Real.dist_eq] at ht
  rw [ha,Real.norm_eq_abs, Real.norm_eq_abs] at hv
  refine hv.trans_lt ((mul_lt_mul_of_pos_left ht (by positivity : 0 < W/4)).trans_eq ?_)
  rw [← hε]
  ring

variable {f : ℂ → ℝ} {P x : ℂ} {r C : ℝ}

def slice (f : ℂ → ℝ) (x : ℂ) (s ε r : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo (-π) π, ENNReal.ofReal r *
    (band f s ε).indicator (1 : ℂ → ℝ≥0∞) (point x r t)

theorem slice_lower (hr : 0 < r) (hi : sphere x r ⊆ inside)
    {S : Set ℝ} {c : ℝ} (hm : MeasurableSet S) (hs : S ⊆ Ioo (c - π) (c + π))
    (hb : ∀ t ∈ S, |f (point x r t) - s| < ε) :
    ENNReal.ofReal r * volume S ≤ slice f x s ε r := by
  let g := fun t => ENNReal.ofReal r *
    (band f s ε).indicator (1 : ℂ → ℝ≥0∞) (point x r t)
  have hp : Function.Periodic g (2 * π) := (point_periodic x r).comp
    (fun z => ENNReal.ofReal r * (band f s ε).indicator (1 : ℂ → ℝ≥0∞) z)
  calc
    _ = ∫⁻ _ in S, ENNReal.ofReal r := by rw [setLIntegral_const]
    _ = ∫⁻ t in S, g t := by
      apply setLIntegral_congr_fun hm
      intro t ht
      have hmem : point x r t ∈ band f s ε :=
        ⟨inside_subset (hi (point_mem x hr.le t)),mem_ball.mpr
          (by rw [Real.dist_eq]; exact hb t ht)⟩
      simp [g,hmem]
    _ ≤ ∫⁻ t in Ioo (c - π) (c + π), g t := lintegral_mono_set hs
    _ = _ := angular_shift hp c

theorem fourfold (hs : Sides f P x s r) (hf : ContinuousOn f disc)
    (hc : ContDiffOn ℝ 1 f inside) (hr : 0 < r) (hi : sphere x r ⊆ inside)
    (hC : 0 < C) (hd : 0 < d) (hd' : 4*d ≤ π) (he : C*r*d = ε)
    (hb : ∀ y ∈ sphere x r, ‖fderiv ℝ f y‖ ≤ C)
    (hsmall : ∀ a b, |b-a| ≤ 6*d →
      |deriv (f ∘ point x r) b - deriv (f ∘ point x r) a| ≤ C*r/4) :
    ENNReal.ofReal r * ENNReal.ofReal (8*d) ≤ slice f x s ε r := by
  let g := f ∘ point x r
  have hg : Differentiable ℝ g := fun t => (circle_deriv hc hr hi t).differentiableAt
  by_cases hflat : NearFlat g s d
  · obtain ⟨a,b,ha,hab,hzb⟩ := hflat
    have hl := long_arc hd he (mul_pos hC hr) hg hsmall ha hab hzb
    have hsub : ball a (4*d) ⊆ Ioo (a - π) (a + π) := by
      rw [← Real.ball_eq_Ioo]
      exact ball_subset_ball hd'
    have h := slice_lower (f := f) hr hi measurableSet_ball hsub hl
    rwa [Real.volume_ball,show (2:ℝ)*(4*d) = 8*d by ring] at h
  have ht : ∀ t, f (point x r t) = s → deriv (f ∘ point x r) t ≠ 0 :=
    fun t h hz => hflat ⟨t,t,h,by rw [sub_self,abs_zero]; positivity,hz⟩
  obtain ⟨u,v,w,z,hu,hv,hw,hz,hu',hv',hw',hz'⟩ := four_level_points hs hf hc hr hi ht
  have hu'' : g (u + 2*π) = s := ((point_periodic x r).comp f u).trans hu'
  have sep {a b : ℝ} (ha : g a = s) (hb : g b = s) (hab : a < b) :=
    separated hg.continuous hflat ha hb hab
  obtain ⟨c,S,hm,hvol,hsub,hcover⟩ := four_arcs hd
    (sep hu' hv' hu) (sep hv' hw' hv) (sep hw' hz' hw) (sep hz' hu'' hz)
  rw [← hvol]
  apply slice_lower hr hi hm hsub
  have hone (a : ℝ) (ha : f (point x r a) = s) (t : ℝ) (ht : t ∈ ball a d) :
      |f (point x r t) - s| < ε := by
    rw [← ha,← he]
    apply (angular_estimate hc hr hi hb a t).trans_lt
    rw [mem_ball,Real.dist_eq] at ht
    exact mul_lt_mul_of_pos_left ht (mul_pos hC hr)
  intro t ht'
  rcases hcover t ht' with h|h|h|h
  · exact hone u hu' t h
  · exact hone v hv' t h
  · exact hone w hw' t h
  · exact hone z hz' t h

end Water
