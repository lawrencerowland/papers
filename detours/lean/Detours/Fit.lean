import Detours.Middle

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour


namespace Eye

/-- Three readings can come from one point within a specified uniform
error in *tangent* units. No assumption that this point is on the hill. -/
def fits (E h a b c η : ℝ) :=
  ∃ r z : ℝ, 0 < r ∧ |a-(z-(E-h))/r| ≤ η ∧
    |b-(z-E)/r| ≤ η ∧ |c-(z-(E+h))/r| ≤ η

/-- Exact error threshold for one hypothetical point. End readings
must decrease strictly, as they do for a true compact horizon. -/
theorem tolerance {E h a b c η : ℝ} (hh : 0 < h) (hac : c < a) :
    fits E h a b c η ↔ |a+c-2*b| / 4 ≤ η := by
  constructor
  · rintro ⟨r,z,_,h₁,h₂,h₃⟩
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<4),abs_le]
    have he : (z-(E-h))/r + (z-(E+h))/r = 2*((z-E)/r) := by ring
    rw [abs_le] at h₁ h₂ h₃
    constructor <;> linarith
  intro he
  let r := 2*h/(a-c)
  let u := (a+c-2*b)/4
  let z := E+r*(b+u)
  have hr : 0 < r := div_pos (by positivity) (sub_pos.mpr hac)
  have hg : h/r = (a-c)/2 := by
    unfold r
    field_simp
  have hm : (z-E)/r = b+u := by
    rw [show z-E=r*(b+u) by unfold z;ring,mul_div_cancel_left₀ _ hr.ne']
  have ht : |u| ≤ η := by
    rw [show |u| = |a+c-2*b|/4 by unfold u;rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]]
    exact he
  refine ⟨r,z,hr,?_,?_,?_⟩
  · rw [show z-(E-h)=z-E+h by ring,add_div,hm,hg,
      show a-(b+u+(a-c)/2)=u by unfold u;ring]
    exact ht
  · rw [hm,show b-(b+u) = -u by ring,abs_neg]
    exact ht
  rw [show z-(E+h)=z-E-h by ring,sub_div,hm,hg,
    show c-(b+u-(a-c)/2)=u by unfold u;ring]
  exact ht

end Eye
end Detours
