import Grooves.Known
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

theorem pick_above {x y : ℝ} {P : ℝ → Prop} (h : x < y) (hp : ∀ᶠ t in 𝓝 x, P t) :
    ∃ t, x < t ∧ t < y ∧ P t := by
  have hl : ∀ᶠ t in 𝓝[>] x, x < t := self_mem_nhdsWithin
  exact (hl.and (((eventually_lt_nhds h).and hp).filter_mono nhdsWithin_le_nhds)).exists

theorem pick_below {x y : ℝ} {P : ℝ → Prop} (h : y < x) (hp : ∀ᶠ t in 𝓝 x, P t) :
    ∃ t, y < t ∧ t < x ∧ P t := by
  have hl : ∀ᶠ t in 𝓝[<] x, t < x := self_mem_nhdsWithin
  exact (((eventually_gt_nhds h).filter_mono nhdsWithin_le_nhds).and
    (hl.and (hp.filter_mono nhdsWithin_le_nhds))).exists

theorem pick_deriv {f : ℝ → ℝ} {x y : ℝ} {P : ℝ → Prop} (h : x < y)
    (hp : ∀ᶠ t in 𝓝 x, P t) (hf : 0 < deriv f x) :
    ∃ t, x < t ∧ t < y ∧ P t ∧ f x < f t := by
  have hd : DifferentiableAt ℝ f x := differentiableAt_of_deriv_ne_zero hf.ne'
  have hl : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hk : Tendsto (fun t : ℝ => x+t) (𝓝[>] 0) (𝓝 x) := by
    simpa only [add_zero] using
      (continuous_const.add continuous_id : Continuous (fun t : ℝ => x+t)).continuousAt
        (x:=0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t⁻¹ • (f (x+t)-f x) :=
    hd.hasDerivAt.tendsto_slope_zero_right.eventually (eventually_gt_nhds hf)
  obtain ⟨t,ht,h₁,h₂,h₃⟩ := (hl.and ((hk.eventually (eventually_lt_nhds h)).and
    ((hk.eventually hp).and hs))).exists
  rw [smul_eq_mul] at h₃
  exact ⟨x+t,by linarith,h₁,h₂,sub_pos.mp (pos_of_mul_pos_right h₃ (by positivity))⟩

namespace Spec
variable (s : Spec) {x y : ℝ}

/-- Even a zero of the horizontal cuts cannot create a new summit.
    Both the cut and its first derivative vanish there. -/
theorem free_slope (hx : x ∈ Ioo (0:ℝ) 1) (hy : |y| < 2)
    (hz : s.B x*s.T (x,y) = 0) :
    0 < deriv (fun u => s.belt (u,y)) x := by
  let k := fun t => s.B t*s.T (t,y)
  have hs : ContDiff ℝ ∞ k := by unfold k;fun_prop
  have hm : IsLocalMin k x := by
    filter_upwards [] with t
    change k x ≤ k t
    rw [show k x = 0 from hz]
    exact mul_nonneg (s.B_bdd t).1 (s.T_bounds _).1
  have hh := ((hs.differentiable (by simp) x).hasDerivAt).mul_const (s.S y-1+s.K y)
  rw [hm.deriv_eq_zero,zero_mul] at hh
  have hd := (((s.H_smooth.differentiable (by simp) x).hasDerivAt).mul_const (s.phi y)).add hh
  have e : (fun u => s.belt (u,y)) = (fun u => s.H u*s.phi y) +
      (fun t => k t*(s.S y-1+s.K y)) := funext fun u => s.belt_exp u y
  rw [e,hd.deriv,add_zero]
  exact mul_pos (s.H_deriv hx) (s.phi_pos hy)

theorem belt_gain (hx : x ∈ Ioo (0:ℝ) 1) (hy : |y| < 2)
    (hz : s.B x*s.T (x,y) = 0) {P : ℝ → Prop} (hp : ∀ᶠ t in 𝓝 x, P t) :
    ∃ t, x < t ∧ t < 1 ∧ P t ∧ s.belt (x,y) < s.belt (t,y) :=
  pick_deriv hx.2 hp (s.free_slope hx hy hz)

theorem belt_improves (hx : x ∈ Ioo (0:ℝ) 1) (hy : |y| < 2) :
    ¬ IsLocalMax s.belt (x,y) := by
  intro hm
  have hb : ∀ᶠ t in 𝓝 y, s.belt (x,t) ≤ s.belt (x,y) :=
    (continuous_const.prodMk continuous_id : Continuous (fun t : ℝ => (x,t))).continuousAt.eventually hm
  have ha : ∀ᶠ t in 𝓝 x, s.belt (t,y) ≤ s.belt (x,y) :=
    (continuous_id.prodMk continuous_const : Continuous (fun t : ℝ => (t,y))).continuousAt.eventually hm
  have hx' : |x| < 2 := by rw [abs_of_pos hx.1];linarith [hx.2]
  obtain ⟨hl,hr⟩ := abs_lt.mp hy
  rcases lt_or_ge y (-s.a) with h|h
  · obtain ⟨t,ht,hu,hk⟩ := pick_above h hb
    exact (s.belt_down hx' hu.le ht hl.le).not_ge hk
  rcases lt_trichotomy y s.a with h₁|rfl|h₁
  · rcases (mul_nonneg (s.B_bdd x).1 (s.T_bounds (x,y)).1).eq_or_lt with hz|hz
    · obtain ⟨t,_,_,hp,hh⟩ := s.belt_gain hx hy hz.symm ha
      exact hh.not_ge hp
    have he : s.T (x,y) = s.T (x,0) := by
      simp only [T,s.V_in x (abs_le.mpr ⟨h,h₁.le⟩),
        s.V_in x (by rw [abs_zero];exact s.ap.le : |(0:ℝ)| ≤ s.a)]
    rw [he] at hz
    obtain ⟨t,ht,hu,hk⟩ := pick_above h₁ hb
    exact (s.belt_strip x h ht hu.le hz).not_ge hk
  · obtain ⟨t,ht,hu,hk⟩ := pick_above hx.2 ha
    rw [s.belt_exit,s.belt_exit] at hk
    have he : |t| = t := abs_of_pos (hx.1.trans ht)
    exact (s.H_up (by rwa [he,abs_of_pos hx.1] : |x| < |t|) (he.trans_le hu.le)).not_ge hk
  obtain ⟨t,ht,hu,hk⟩ := pick_below h₁ hb
  exact (s.belt_up hx' ht.le hu hr.le).not_ge hk

end Spec

end Sharp
end Grooves
