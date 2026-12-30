import Distribution.Decay

open Set Filter Topology Metric
noncomputable section
namespace Distribution

/-!
A fixed diagonal inverse problem. Unknowns have every polynomial
weight bounded. A single exact record leads to equality at all indices.
Only the known background depends on the parameter. -/

def heatFactor (k : ℕ) := Real.exp (-(k:ℝ)^2)

def Matches (Y : ℕ → ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ u : ℕ → ℝ, Rapid id u ∧ ∀ k, heatFactor k * u k = Y k t

theorem matches_iff (Y : ℕ → ℝ → ℝ) (t : ℝ) :
    Matches Y t ↔ Rapid id (fun k => Y k t / heatFactor k) := by
  have hp (k : ℕ) : heatFactor k ≠ 0 := (Real.exp_pos _).ne'
  constructor
  · rintro ⟨u,hu,he⟩
    simpa only [← he,mul_div_cancel_left₀ _ (hp _)] using
      (show Rapid id (fun k => u k) from hu)
  · exact fun h => ⟨_,h,fun k => mul_div_cancel₀ _ (hp k)⟩

/-- Any continuous curve of backgrounds obeys the descriptive upper
bound. The analytic hypotheses are needed only to specify the smaller
class within which all these sets can already be realised. -/
theorem detector_upper {S : Set ℝ} {Y : ℕ → ℝ → ℝ} (hc : ∀ k, Continuous (Y k))
    (he : ∀ t ∈ Icc (0:ℝ) 1, t ∈ S ↔ Matches Y t) : Fsd S :=
  rapid_upper id (a := fun k t => Y k t / heatFactor k)
    (fun k => (hc k).div_const _) (fun t ht => (he t ht).trans (matches_iff _ _))

def fullModes (N : ℕ → ℕ) (a : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ :=
  Function.extend N a 0

def background (N : ℕ → ℕ) (a : ℕ → ℂ → ℂ) (k : ℕ) (t : ℝ) :=
  heatFactor k * (fullModes N a k t).re

theorem modes_match {r : ℕ} {N : ℕ → ℕ} {a : ℕ → ℂ → ℂ}
    (h : Modes r N a) (t : ℝ) :
    Matches (background N a) t ↔ Rapid N (fun m => (a m t).re) := by
  have onN (m : ℕ) : fullModes N a (N m) = a m :=
    h.inc.injective.extend_apply _ _ _
  constructor
  · rintro ⟨u,hu,he⟩ d
    obtain ⟨J,hJ⟩ := hu d
    refine ⟨J,fun m => ?_⟩
    have heq := mul_left_cancel₀ (show heatFactor (N m) ≠ 0 from (Real.exp_pos _).ne')
      (show heatFactor (N m) * u (N m) = heatFactor (N m) * (fullModes N a (N m) t).re
        from he _)
    rw [onN] at heq
    dsimp only
    rw [← heq]
    exact hJ (N m)
  intro hr
  refine ⟨fun k => (fullModes N a k t).re,?_,fun k => rfl⟩
  intro d
  obtain ⟨J,hJ⟩ := hr d
  refine ⟨J,fun k => ?_⟩
  by_cases he : ∃ m, N m = k
  · obtain ⟨m,rfl⟩ := he
    simpa only [onN, id_eq] using hJ m
  simp [fullModes,Function.extend_apply' _ _ _ he]

theorem modes_continuous {r : ℕ} {N : ℕ → ℕ} {a : ℕ → ℂ → ℂ}
    (h : Modes r N a) (k : ℕ) : Continuous (background N a k) := by
  have hd : Differentiable ℂ (fullModes N a k) := by
    unfold fullModes
    by_cases he : ∃ m, N m = k
    · obtain ⟨m,rfl⟩ := he
      rw [h.inc.injective.extend_apply]
      exact h.entire m
    rw [Function.extend_apply' _ _ _ he]
    exact differentiable_const _
  exact continuous_const.mul
    (Complex.continuous_re.comp (hd.continuous.comp Complex.continuous_ofReal))

/-- Exact classification for one fixed operator. A background in the
realising direction can be chosen with entire modes, exponential disc
bounds, a geometric lower bound on
frequency growth and arbitrarily many
prescribed orders of polynomial control on the real line. -/
theorem detector_classification (S : Set ℝ) (r : ℕ) :
    Fsd S ↔ ∃ N a, Modes r N a ∧
      ∀ t ∈ Icc (0:ℝ) 1, t ∈ S ↔ Matches (background N a) t := by
  constructor
  · intro h
    obtain ⟨N,a,ha,he⟩ := spectral_realisation h r
    exact ⟨N,a,ha,fun t ht => (he t ht).trans (modes_match ha t).symm⟩
  rintro ⟨N,a,ha,he⟩
  exact detector_upper (modes_continuous ha) he

end Distribution
