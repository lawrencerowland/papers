import Grooves.Exposure
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

namespace Dome
variable {s : Spec} (D : Dome s) {x y u v i : ℝ} {p q : Plane}

theorem central_mean (hp : D.z (west p) ≤ s.R) :
    mean D.land (turn D.land) p = (D.F (west p)+D.F (reflect (west p)))/2 := by
  rcases p with ⟨x,y⟩
  obtain ⟨a,b⟩ := D.core_pair (D.z_in hp)
  rw [mean,a,b]

theorem reads_high (h : D.z (west p) = s.R) : 800-s.η ≤ mean D.land (turn D.land) p := by
  rw [D.central_mean h.le]
  have he := D.z_eq h
  linarith [D.rim_high _ he,D.rim_high _ ((rho_reflect _).trans he)]

theorem Core_clear (h : D.z (west p) = s.R) : 1-s.R ≤ |p.2| := by
  have ht : |p.2+1| ≤ s.R := (rho_y (west p)).trans_eq (D.z_eq h)
  linarith [neg_le_abs p.2,le_abs_self (p.2+1)]

/-- Convert the data of one summit to actual height readings on the
    whole map. The side at Q is handled by reversing the walk. -/
def core : Core D.land (turn D.land) s.L s.η where
  s := D.z ∘ west
  cont := D.cont.comp west_smooth.continuous
  R := s.R
  radius := s.length_R
  Rlt := s.Rs
  start := by
    rw [Function.comp_apply,show west P = 0 by ext <;> norm_num [west,P],D.origin]
  separator := by
    rintro ⟨x,y⟩ (hx : x = 0)
    have hh := left_out hx.ge y
    rw [Function.comp_apply,D.ext _ (s.Rs.le.trans hh)]
    exact hh
  at_R := fun _ h => D.reads_high h
  κ := D.κ
  nonneg := D.nonneg
  small := D.small
  n := D.n
  h := D.h
  amplitude := D.amplitude
  rim := D.rim
  pit := D.pit
  first := D.first
  last := D.last
  order := D.order
  high := by
    intro i hi p hp
    exact (D.central_mean (le_trans hp.le (D.rim_le i hi))).trans (D.high i hi _ hp)
  low := by
    intro i hi p hp
    have hl := (D.order i hi).2.trans (D.rim_le (i+1) hi)
    exact (D.central_mean (le_trans hp.le hl)).trans (D.low i hi _ hp)

def link : Link D.land (turn D.land) s.η D.core.s D.core.R := by
  apply s.attached (r:=D.z ∘ west) (fun _ h => D.Core_clear h)
  · intro y _
    exact ⟨D.land_axis y,by
      change D.land (-0,-y) = _
      rw [neg_zero,D.land_axis]⟩
  rintro ⟨x,y⟩ _ ha
  exact D.band_pair ha

theorem distinct : D.land ≠ turn D.land := by
  let J := s.cuts.train
  let x := Sharp.pit J.n 1 0
  have hn : (1:ℝ) ≤ J.n := by exact_mod_cast J.hn
  have hx : |x| ≤ 1/2 := by
    unfold x Sharp.pit
    rw [abs_div,abs_of_pos (by linarith : (0:ℝ) < J.n),
      div_le_iff₀ (by linarith : (0:ℝ) < J.n)]
    norm_num
    exact J.hn
  have hk : 0 < s.B x := J.hp.trans_eq (J.deep 1 J.hn 0 Nat.zero_lt_one).symm
  have hu : s.c*|x|+3*s.η ≤ s.V (x,s.a) := by
    rw [s.V_in x (abs_of_pos s.ap).le]
    linarith [(s.H_inner (show |x| ≤ 1 by linarith)).1,s.small,s.cd,s.ds,
      mul_le_mul_of_nonneg_left hx (show 0 ≤ s.c by linarith [s.cp])]
  have he := s.T_full hu
  obtain ⟨ha,hb⟩ := D.band_pair (he.trans_ne one_ne_zero)
  intro h
  have hf := s.belt_diff x s.a
  rw [he,s.S_right le_rfl,abs_one,mul_one,mul_one,← ha,← hb,← h,sub_self,abs_zero] at hf
  linarith

end Dome

end Sharp
end Grooves
