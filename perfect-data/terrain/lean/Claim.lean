import Missing.Combined

/-! Expected types, including the observation and regularity assumptions
in the original variables, independently of the special coordinates. -/
noncomputable section
open Set Filter Topology MeasureTheory Paired

example (E : Set ℝ) (hc : IsCompact E) (hn : E.Nontrivial)
    (hb : E ⊆ Ioo 0 800) (hz : BoxZero E) :
    ∃ μ : Measure ℝ, ∀ s : ℝ,
      (∃ f, LocalTerrain f ∧ Measure.map f ground = μ ∧ bestPass f = s) ↔
        s ∈ E ∧ s ≠ sInf E := Missing.exact_survey hc hn hb hz

example :
    ∃ μ : Measure ℝ,
      (∀ s : ℝ, (∃ f, LocalTerrain f ∧ Measure.map f ground = μ ∧ bestPass f = s) ↔
        ∃ n : ℕ, s = 400 + 50 / 2^n) ∧
      (¬ ∃ f, LocalTerrain f ∧ Measure.map f ground = μ ∧ bestPass f = 400) ∧
      ¬ IsClosed (choices μ) ∧
      ∀ f, LocalTerrain f → Measure.map f ground = μ →
        ∃ p ∈ Sard.inner, f p = 400 ∧ fderiv ℝ f p = 0 ∧
          ¬ (fderiv ℝ (fderiv ℝ f) p).IsInvertible := by
  obtain ⟨μ,h,ha,hc,hs⟩ := Missing.halving
  refine ⟨μ,?_,?_,hc,hs⟩
  · intro s
    rw [neighbourhood_choices] at h
    have he := Set.ext_iff.mp h s
    simpa only [mem_setOf_eq,mem_range,Missing.level,eq_comm] using he
  rwa [neighbourhood_choices] at ha

example (μ : Measure ℝ) (s : ℝ)
    (h : ∃ f, LocalTerrain f ∧ Measure.map f ground = μ ∧ bestPass f = s)
    (A : ℝ) (hA : 0 < A) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      A * ε ≤ μ.real (Ioo (s - ε) (s + C * ε ^ 2)) ∧
      A * ε ≤ μ.real (Ioo (s - C * ε ^ 2) (s + ε)) := by
  apply Missing.unequal_bands _ hA
  rwa [neighbourhood_choices]

example (μ : Measure ℝ) (s : ℝ)
    (h₁ : ∃ K : ℝ, ∀ᶠ u : ℝ in 𝓝[>] 0, μ.real (Ioo (s-u) s) ≤ K*u)
    (h₂ : Tendsto (fun u => μ.real (Ico s (s+u)) / Real.sqrt u) (𝓝[>] 0) (𝓝 0)) :
    ¬ ∃ f, LocalTerrain f ∧ Measure.map f ground = μ ∧ bestPass f = s := by
  have e := Missing.excluded h₁ h₂
  rwa [neighbourhood_choices] at e

open Missing Metric

example (f : Sard.Plane → ℝ) (hf : Admissible f) (m : ℝ) (p : Sard.Plane)
    (h : ∀ q ∈ Sard.frame, f q = m → fderiv ℝ f q = 0 → q = p)
    (c R : ℝ) (hc : 0 < c) (hR : 0 < R)
    (hmin : ∀ q ∈ ball p R, m + c * (q.2 - p.2)^2 ≤ f q) :
    m ∉ choices (Measure.map f ground) := hollow_excluded hf h hR hc hmin

example (f : Sard.Plane → ℝ) (hf : LocalTerrain f) (m : ℝ) (hm : 0 < m)
    (h : m ∈ closure (choices (Measure.map f ground) \ {m})) :
    ∃ q ∈ Sard.inner, f q = m ∧ fderiv ℝ f q = 0 ∧
      ¬ (fderiv ℝ (fderiv ℝ f) q).IsInvertible := mandatory_singular hf hm h

example (E : Set ℝ) (h : Thin E) (hn : E.Nontrivial) :
    ∃ P : Plan E, ∀ s ∈ E \ {P.m}, ∃ W : Cut P, P.metres (P.h W.r) = s ∧
      ∀ z, below W.C 0 W.τ z + below W.D 0 W.d z = below P.h 0 (1/2) z := by
  obtain ⟨P⟩ := has_plan h hn
  refine ⟨P,?_⟩
  intro s hs
  obtain ⟨W,hW⟩ := cut_for P hs
  exact ⟨W,hW,W.split_length⟩

example {E : Set ℝ} {P : Plan E} (W V : Cut P) :
    Measure.map W.R (volume.restrict (Icc (-1) 1)) +
    Measure.map W.T (volume.restrict (Icc (-1) 2)) =
    Measure.map V.R (volume.restrict (Icc (-1) 1)) +
    Measure.map V.T (volume.restrict (Icc (-1) 2)) := W.profiles_equal V

example :
    ∃ (μ : Measure ℝ) (F : ℕ → Sard.Plane → ℝ) (a c : ℝ) (b : ℕ → ℝ),
      choices μ = Set.range (fun n : ℕ => (400:ℝ) + 50 / 2^n) ∧
      a ∈ Ioo (0:ℝ) 2 ∧ 0 < c ∧ Tendsto b atTop (𝓝 0) ∧
      TendstoUniformlyOn (fun n y => F n (0,y)) (fun y => 400 - c*|y|) atTop (Icc (-a) a) ∧
      (¬ DifferentiableAt ℝ (fun y : ℝ => 400 - c*|y|) 0) ∧
      ∀ n, Admissible (F n) ∧ Measure.map (F n) ground = μ ∧
        bestPass (F n) = 400 + 50 / 2^n ∧
        (∀ x ∈ Icc (-a) a, ∀ y ∈ Icc (-a) a, |F n (0,x)-F n (0,y)| ≤ c*|x-y|) ∧
        b n ∈ Ioo (0:ℝ) (1/4) ∧ F n (0,b n) = 400 ∧
        deriv (fun t => F n (0,t)) (b n) = -c ∧
        ∃ t ∈ Ioo (-b n) (b n), deriv (deriv (fun y => F n (0,y))) t ≤ -c^2 * 2^n / 200 := by
  obtain ⟨μ,F,a,c,he,_,_,hf,ha,ha',hc,hl,⟨b,hb,ht⟩,hu,hd⟩ := Missing.halving_corner
  exact ⟨μ,F,a,c,b,he,⟨ha,ha'⟩,hc,hb,hu,hd,
    fun n => ⟨(hf n).1,(hf n).2.1,(hf n).2.2,hl n,ht n⟩⟩

example (μ : Measure ℝ) [IsFiniteMeasure μ] (m H r : ℝ) (hm : m ∈ Ioo (0:ℝ) 800)
    (hlo : ∃ K : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, μ.real (Ioo (m-t) m) ≤ K*t)
    (hhi : Tendsto (fun t => μ.real (Ico m (m+t)) / Real.sqrt t) (𝓝[>] 0) (𝓝 0))
    (hH : 0 < H) (hr : 0 < r) :
    ∃ l ∈ Ioo (m-r) m, ∃ u ∈ Ioo m (m+r), ∃ η : ℝ, 0 < η ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ f, LocalTerrain f → |bestPass f-m| < δ →
        |(Measure.map f ground).real (Ioi l) - μ.real (Ioi l)| ≤ η →
        |(Measure.map f ground).real (Ioi u) - μ.real (Ioi u)| ≤ η →
        ∃ p ∈ Sard.inner, H < ‖fderiv ℝ (fderiv ℝ f) p‖ :=
  two_readings hm ⟨hlo,hhi⟩ hH hr

example :
    ∃ μ : Measure ℝ, choices μ = range (fun n : ℕ => (400:ℝ) + 50 / 2^n) ∧
      ∀ F : ℕ → Sard.Plane → ℝ, (∀ n, LocalTerrain (F n)) →
        (∀ n, Measure.map (F n) ground = μ) →
        Tendsto (fun n => bestPass (F n)) atTop (𝓝 400) →
        ∀ H : ℝ, 0 < H → ∀ᶠ n : ℕ in atTop,
          ∃ p ∈ Sard.inner, H < ‖fderiv ℝ (fderiv ℝ (F n)) p‖ := by
  letI := ground_finite
  obtain ⟨μ,F,_,_,he,_,hs,hf,_⟩ := halving_corner
  haveI : IsFiniteMeasure μ := (hf 0).2.1 ▸ Measure.isFiniteMeasure_map ground (F 0)
  exact ⟨μ,he,fun _ h e t _ hH => all_sequences (by norm_num) hs h e t hH⟩

example (g : Sard.Plane → ℝ) (hg : LocalTerrain g) (m : ℝ) (hm : m ∈ Ioo (0:ℝ) 800) :
    ∃ H : ℝ, 0 < H ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : ℝ, |z-m| < ρ →
      ∃ f, LocalTerrain f ∧ (∀ p ∈ Sard.inner, ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ H) ∧
      bestPass f = m ∧
      (Measure.map f ground).real (Ioi z) = (Measure.map g ground).real (Ioi z) :=
  Single.one_reading hg hm

example (g : Sard.Plane → ℝ) (hg : LocalTerrain g)
    (S : Finset ℝ) (h : ℝ) (hh : 0 < h ∧ h < 800) :
    ∃ f : Sard.Plane → ℝ, LocalTerrain f ∧ bestPass f = h ∧
      ∀ z ∈ S, (Measure.map f ground).real (Ioi z) = (Measure.map g ground).real (Ioi z) :=
  finite_readings hg S hh
