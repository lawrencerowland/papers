import Cannot17
import MarginalBits
import Recolour

/-! Exact threshold in the original colours. -/
namespace Eighteen
open Classical
noncomputable section

theorem too_short (d : Bool) : ¬Possible d 17 := by
  rintro ⟨p,h,b⟩
  exact Lower.no_seventeen (to_quarter d h) (changed d (agree_hit d) b)

theorem enough_sites (d : Bool) : Possible d 18 := by
  obtain ⟨p,h,b⟩ := Upper.eighteen
  exact ⟨recode d p,recovers d h,changed d (hit_agree d) b⟩

theorem exact_wait (d : Bool) (k : ℕ) : Possible d k ↔ 18 ≤ k := by
  constructor
  · rintro ⟨p,h,b⟩
    by_contra! v
    exact too_short d ⟨p,h,h.monotone b (by omega)⟩
  · intro v
    obtain ⟨p,h,b⟩ := enough_sites d
    exact ⟨p,h,h.monotone b v⟩

end
end Eighteen
