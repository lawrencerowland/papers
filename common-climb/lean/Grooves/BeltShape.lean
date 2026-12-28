import Grooves.Belt
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

namespace Spec
variable (s : Spec) {x y u v : ℝ}

theorem belt_row (x y : ℝ) (hy : |y| ≤ s.a) :
    s.belt (x,y) = s.H x+s.B x*s.T (x,0)*(s.S y-1) := by
  have e : s.T (x,y) = s.T (x,0) := by
    simp only [T,s.V_in x hy,s.V_in x (by rw [abs_zero];exact s.ap.le : |(0:ℝ)| ≤ s.a)]
  rw [s.belt_exp,s.V_in x hy,e,s.K_low hy,add_zero]

theorem belt_along (hx : |x| < 2) (hu : s.a ≤ |u|) (h : |u| < |v|)
    (hv : |v| ≤ 2) (hs : s.S u = s.S v) : s.belt (x,v) < s.belt (x,u) := by
  have hp := s.phi_strict hu h hv
  have hm : s.B x*s.W < s.H x := by
    rcases le_total |x| 1 with ha|ha
    · linarith [(s.B_bdd x).2.2.2,(s.H_inner ha).1,s.small]
    rw [show s.B x = 0 from s.cuts.out x ha,zero_mul]
    exact s.H_pos hx
  have he := (abs_le.mp (s.weight_column x hs)).1
  rw [abs_of_pos (sub_pos.mpr hp)] at he
  have hk := mul_le_mul_of_nonneg_left he (s.B_bdd x).1
  change s.H x*s.phi v + s.B x*s.weight (x,v) <
    s.H x*s.phi u + s.B x*s.weight (x,u)
  linarith [mul_lt_mul_of_pos_right hm (sub_pos.mpr hp)]

theorem belt_up (hx : |x| < 2) (hu : s.a ≤ u) (h : u < v) (hv : v ≤ 2) :
    s.belt (x,v) < s.belt (x,u) := by
  have eu : |u| = u := abs_of_pos (s.ap.trans_le hu)
  have ev : |v| = v := abs_of_pos ((s.ap.trans_le hu).trans h)
  exact s.belt_along hx (by rw [eu];exact hu) (by rw [eu,ev];exact h)
    (by rw [ev];exact hv) ((s.S_right hu).trans (s.S_right (hu.trans h.le)).symm)

theorem belt_down (hx : |x| < 2) (hu : u ≤ -s.a) (h : v < u) (hv : -2 ≤ v) :
    s.belt (x,v) < s.belt (x,u) := by
  have eu : |u| = -u := abs_of_neg (by linarith [s.ap])
  have ev : |v| = -v := abs_of_neg (by linarith [s.ap])
  exact s.belt_along hx (by rw [eu];linarith) (by rw [eu,ev];linarith)
    (by rw [ev];linarith) ((s.S_left hu).trans (s.S_left (h.le.trans hu)).symm)

theorem belt_strip (x : ℝ) (hu : -s.a ≤ u) (h : u < v) (hv : v ≤ s.a)
    (ha : 0 < s.B x*s.T (x,0)) : s.belt (x,u) < s.belt (x,v) := by
  rw [s.belt_row x u (abs_le.mpr ⟨hu,h.le.trans hv⟩),s.belt_row x v (abs_le.mpr ⟨hu.trans h.le,hv⟩)]
  exact add_lt_add_left (mul_lt_mul_of_pos_left
    (sub_lt_sub_right (s.S_strict hu h hv) _) ha) _

theorem belt_reading {f g : Plane → ℝ} (hv : s.c*|x|+3*s.η ≤ s.V (x,y))
    (hf : f (x,y) = s.belt (x,y)) (hg : g (x,y) = s.belt (x,-y)) :
    Reading f g s.B s.H s.a (x,y) := by
  have hu := s.T_full hv
  have hi := s.active_x (show s.c*|x| ≤ s.V (x,y) by linarith [s.hp])
  have hp : X (x,y) ∈ band := ⟨neg_le_neg hi.le,neg_nonpos.mpr (abs_nonneg _)⟩
  have eb : s.B (X (x,y)) = s.B x := s.B_flip _
  have eh : s.H (X (x,y)) = s.H x := s.H_negabs _
  have hk : |f (x,y)-g (x,y)| = 2*s.B x*|s.S y| := by
    rw [hf,hg,s.belt_diff,hu,mul_one]
  refine ⟨hp,?_,?_,?_,?_⟩
  · intro h
    rw [eb] at h
    rw [h,mul_zero,zero_mul] at hk
    exact sub_eq_zero.mp (abs_eq_zero.mp hk)
  · change |y| ≤ s.a → _
    intro hy
    rw [hf,hg,s.belt_flip,s.belt_exp,s.V_in _ hy,hu,s.K_low hy,eh,eb]
    ring
  · change |y| = s.a → _
    intro hy
    rw [eh,hf,hg]
    rcases le_total 0 y with h|h
    · rw [abs_of_nonneg h] at hy
      exact Or.inl (by rw [hy,s.belt_exit])
    rw [abs_of_nonpos h] at hy
    exact Or.inr (by rw [hy,s.belt_exit])
  intro hy
  rw [hk,s.S_abs hy,mul_one,eb]

/-- It suffices for the assembled terrain to coincide with the belt on
    the central meridian and wherever the cutoff is live. -/
def attached {f g : Plane → ℝ} {r : Plane → ℝ} (hr : ∀ p : Plane, r p = s.R → 1-s.R ≤ |p.2|)
    (h₀ : ∀ y ∈ strip, f (0,y) = s.belt (0,y) ∧ g (0,y) = s.belt (0,-y))
    (ha : ∀ p ∈ frame, s.T p ≠ 0 → f p = s.belt p ∧ g p = s.belt (p.1,-p.2)) :
    Link f g s.η r s.R where
  c := s.c
  e := s.a
  V := s.V
  cont := s.V_smooth.continuous
  H := s.H
  mono := s.H_anti
  low x hx := by
    have h := s.H_inner (show |x| ≤ 1 by rw [abs_of_nonpos hx.2];linarith [hx.1])
    exact ⟨h.1,by linarith [h.2,s.hs]⟩
  B := s.B
  pulses := s.cuts.train
  start := by
    rintro ⟨x,y⟩ _ he
    have hh := s.V_core (hr (x,y) he) x
    have hn : s.c*(-|x|) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (by linarith [s.cp]) (neg_nonpos.mpr (abs_nonneg _))
    change s.V (x,y)+s.c*(-|x|) ≤ _
    linarith [s.hp]
  stop := by
    rintro ⟨x,y⟩ hp hx
    change x = 0 at hx
    subst x
    rw [← square_eq] at hp
    obtain ⟨hf,hg⟩ := h₀ y hp.2
    rw [mean,hf,hg]
    exact s.belt_sum _ _
  ceiling := by
    rintro ⟨x,y⟩ hp hh
    change 3*s.η ≤ s.V (x,y)+s.c*(-|x|) at hh
    have hu := s.T_full (show s.c*|x|+3*s.η ≤ s.V (x,y) by linarith)
    obtain ⟨hf,hg⟩ := ha (x,y) hp (by rw [hu];norm_num)
    rw [mean,hf,hg]
    exact s.belt_sum _ _
  data := by
    rintro ⟨x,y⟩ hp hh
    change 3*s.η ≤ s.V (x,y)+s.c*(-|x|) at hh
    have hv : s.c*|x|+3*s.η ≤ s.V (x,y) := by linarith
    obtain ⟨hf,hg⟩ := ha (x,y) hp (by rw [s.T_full hv];norm_num)
    exact s.belt_reading hv hf hg

end Spec

end Sharp
end Grooves
