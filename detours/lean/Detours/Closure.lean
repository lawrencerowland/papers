import Detours.Upward

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Jump

variable {f : Plane → ℝ} {s d u : ℝ}

/-- Spend an arbitrarily small extra amount of distance to get strictly above
the old water level everywhere, once critical contacts have been avoided. -/
theorem improve (hf : Admissible f) (hs : 0 < s)
    (T : Trip (allow f s (critical f s)) P Q d) (hu : 0 < u) :
    ∃ t > s, crosses f t (d+u) := by
  obtain ⟨K,hk,hK⟩ := slope hf
  have he : Tendsto (fun x : ℝ => K*x) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_id.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).const_mul K
  have ht : Tendsto (fun x : ℝ => (1+2*x*K)*d) (𝓝[>] 0) (𝓝 d) := by
    simpa using (show Continuous (fun x : ℝ => (1+2*x*K)*d) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x:=0) |>.tendsto
  obtain ⟨a,ha,hb,hc,hd⟩ := ((show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin).and
    ((room hf hs).and ((he.eventually (gt_mem_nhds zero_lt_one)).and
      (ht.eventually (gt_mem_nhds (lt_add_of_pos_right d hu)))))).exists
  let γ := push f a ∘ T.go
  have H (x : ℝ) : γ x ∈ frame := hb _ (T.inside x).1
  have hm (x : ℝ) : s < f (γ x) := move hf hk hK ha hc (T.inside x) (H x)
  have hv : Continuous γ := (push_cont hf a).comp T.lipschitz.continuous
  obtain ⟨b,hb',hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr T.nonneg)
    (hf.smooth.continuous.comp hv).continuousOn
  let v := fun t : ℝ => (1+2*a*K)*t
  have hw : Nonempty (Trip (Water.Detour.dry f (f (γ b))) (γ 0) (γ d) (v d-v 0)) := by
    apply clock (γ:=γ) (v:=v) (K:=Water.Detour.dry f (f (γ b))) T.nonneg (fun x hx => ⟨H x,hmin hx⟩) (by unfold v;fun_prop)
    intro x _ y _ hxy
    apply le_trans (push_span ha hK hk (T.inside x).1.1 (T.inside y).1.1)
    unfold v
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (T.speed x y hxy) (by positivity)
  have h₁ : γ 0 = P := by rw [show γ 0 = push f a (T.go 0) from rfl,T.start,fix_max hf (Or.inl rfl)]
  have h₂ : γ d = Q := by rw [show γ d = push f a (T.go d) from rfl,T.stop,fix_max hf (Or.inr rfl)]
  rw [h₁,h₂,show v 0 = 0 from mul_zero _,sub_zero] at hw
  exact ⟨_,hm b,Water.Detour.slow hw.some (show v d < d+u from hd).le⟩

def shuts (f : Plane → ℝ) (s : ℝ) :=
  ∃ d u : ℝ, 0 < u ∧ crosses f s d ∧ ∀ t > s, ¬ crosses f t (d+u)

theorem detectable (hf : Admissible f) (hs : 0 < s) (ht : s < 800)
    (hc : shuts f s) : s ∈ MountainPasses.exceptional (law f) := by
  obtain ⟨d,u,hu,hx,h⟩ := hc
  by_contra hh
  have h' := remove_finite hf hs ht hh hx (finite_contacts hf hs hh) Subset.rfl (half_pos hu)
  obtain ⟨t,ht',hT⟩ := improve hf hs h'.some (half_pos hu)
  apply h t ht'
  rwa [show d+u = d+u/2+u/2 by ring]

/-- A single, explicit null set works for every terrain with this height law. -/
theorem warning (μ : Measure ℝ) [IsFiniteMeasure μ] :
    volume (MountainPasses.exceptional μ) = 0 ∧
    ∀ g, Admissible g → Measure.map g ground = μ →
      ∀ t ∈ Ioo (0:ℝ) 800, shuts g t →
        Tendsto (fun h : ℝ => μ.real (ball t h)/(2*h)) (𝓝[>] 0) atTop := by
  refine ⟨MountainPasses.exceptional_null μ,?_⟩
  rintro g hg rfl t ht h
  exact detectable hg ht.1 ht.2 h

end Jump
end Detours
