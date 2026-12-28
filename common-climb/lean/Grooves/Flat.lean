import Grooves.FixedRecord
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

open Route
variable {N : Ruler} {x y a b e : ℝ}

/-- There is a segment through the diagonal on which the norm is constant. -/
def Flat (N : Ruler) := ∃ e ∈ Ioc (0:ℝ) 1, N.norm (1+e) (1-e) = N.diag
theorem coordinate_flat : Flat coordinate := by
  refine ⟨1,by norm_num,?_⟩
  norm_num [coordinate,Ruler.diag]

theorem euclidean_round : ¬ Flat euclidean := by
  rintro ⟨e,he,h⟩
  rw [eDiag] at h
  change √((1+e)^2+(1-e)^2) = √2 at h
  have hn := congrArg (fun z : ℝ => z^2) h
  simp only [Real.sq_sqrt (by positivity : 0 ≤ (1+e)^2+(1-e)^2),root_square] at hn
  nlinarith [he.1]

theorem base_distance (N : Ruler) : N.step P Q = 2*N.diag := by
  change N.norm (-1-1) (-1-1) = _
  rw [N.along]
  norm_num

theorem diagonal_charge (ha : 0 ≤ a) (N : Ruler) :
    N.norm a b ≤ a*N.diag+|b-a| := by
  simpa only [add_zero,add_sub_cancel,add_sub_cancel_left,N.along,N.straight,abs_of_nonneg ha,
    show a+(b-a) = b by ring] using N.triangle a a 0 (b-a)

theorem flat_sector (he : 0 < e) (hf : N.norm (1+e) (1-e) = N.diag)
    (hab : |a-b| ≤ e*(a+b)) :
    N.norm a b ≤ N.diag*((a+b)/2) := by
  let u := (a+b+(a-b)/e)/4
  let v := (a+b-(a-b)/e)/4
  have hu : 0 ≤ u := by
    have h : -(a+b) ≤ (a-b)/e := (le_div_iff₀ he).mpr (by linarith [(abs_le.mp hab).1])
    unfold u
    linarith
  have hv : 0 ≤ v := by
    have h : (a-b)/e ≤ a+b := (div_le_iff₀ he).mpr (by linarith [(abs_le.mp hab).2])
    unfold v
    linarith
  have hx : u*(1+e)+v*(1-e) = a := by
    unfold u v
    field_simp
    ring
  have hy : u*(1-e)+v*(1+e) = b := by
    unfold u v
    field_simp
    ring
  have hh := N.triangle (u*(1+e)) (u*(1-e)) (v*(1-e)) (v*(1+e))
  rw [hx,hy,N.scale u hu,N.scale v hv,N.swap (1-e),hf] at hh
  apply hh.trans
  unfold u v
  exact le_of_eq (by ring)

theorem fits_distance {f : Plane → ℝ} (h : fitsR N f a b) : N.step P Q ≤ a := by
  obtain ⟨T,_⟩ := h
  simpa only [T.start,T.stop,sub_zero] using T.speed 0 a T.nonneg

end Sharp
end Grooves
