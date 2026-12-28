import Grooves.Dichotomy
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

namespace Tilt
open Route
variable (A : Tilt) (B : Pulse) {n i : ℕ} {x y t a b d e : ℝ} {p q u v : Plane} {N : Ruler}

def blank : Pulse :=
  ⟨fun _ => 0,contDiff_const,fun _ => by norm_num,fun _ _ => rfl,fun _ _ => rfl⟩

theorem blank_eq : A.mapH blank = back := by
  ext p
  simp [mapH,blank,back,cut]

theorem back_ok : Admissible back := by
  obtain ⟨H,_⟩ := Tilt.choose (show (0:ℝ)<1 by norm_num)
  rw [← H.blank_eq]
  exact H.admissible _

theorem back_pass : bestPass back = 400 := by
  obtain ⟨H,_⟩ := Tilt.choose (show (0:ℝ)<1 by norm_num)
  obtain ⟨d,hd⟩ := H.known blank euclidean
  rw [← H.blank_eq]
  exact actual_pass (H.admissible _) (H.mid_le _) hd

theorem back_direct (N : Ruler) : fitsR N back (N.step P Q) 400 := by
  have hc : IsClosed {z | fitsR N back z 400} :=
    (Climb.Map.closed N back_ok.smooth.continuous).preimage (continuous_id.prodMk continuous_const)
  have hh : Ioi (N.step P Q) ⊆ {z | fitsR N back z 400} := by
    intro z hz
    change N.step P Q < z at hz
    obtain ⟨H,h⟩ := Tilt.choose (show 0 < (z-N.step P Q)/2 by linarith)
    have hv := H.close_distance blank N (show 12*H.β ≤ z-N.step P Q by linarith)
    rw [H.blank_eq,add_sub_cancel] at hv
    exact hv
  have hu := closure_minimal hh hc
  rw [closure_Ioi] at hu
  exact hu left_mem_Ici

theorem plain_record (N : Ruler) (d b : ℝ) :
    fitsR N back d b ↔ N.step P Q ≤ d ∧ 400 ≤ b := by
  constructor
  · intro h
    refine ⟨fits_distance h,?_⟩
    obtain ⟨H,_⟩ := Tilt.choose (show (0:ℝ)<1 by norm_num)
    rw [← H.blank_eq] at h
    exact (H.feasible blank N b).mp ⟨_,h⟩
  rintro ⟨hd,hb⟩
  exact wait_until (back_direct N) hd hb

theorem back_price (N : Ruler) : price N back back = 400 := by
  have hh : ∀ f ∈ ({back,back} : TerrainSet), Admissible f := by
    simpa using back_ok
  have hmem : 400 ∈ fees N back back := by
    obtain ⟨T,hT⟩ := back_direct N
    refine ⟨_,(shared_iff hh).mp ⟨T,?_⟩⟩
    intro f hf
    simp only [Set.pair_eq_singleton,mem_singleton_iff] at hf
    exact hf.symm ▸ hT
  refine le_antisymm (csInf_le (bounded_below _ _ _) hmem) (le_csInf ⟨400,hmem⟩ ?_)
  rintro b ⟨d,hd⟩
  obtain ⟨T,hT⟩ := (shared_iff hh).mpr hd
  exact ((plain_record N d b).mp ⟨T,hT _ (Or.inl rfl)⟩).2

end Tilt

end Sharp
end Grooves
