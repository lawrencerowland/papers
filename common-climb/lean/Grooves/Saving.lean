import Grooves.Ceiling
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

open Route
namespace Splice

variable {d r t L s b : ℝ} {p q v : Plane} {f g : Plane → ℝ}

/-- Neither continuity of the account nor existence of a minimising account is required. -/
theorem cross (z : ℝ → ℝ) (hd : 0 ≤ d) (hL : 0 < L)
    (h0 : z 0 ≤ s) (h1 : s ≤ z d)
    (hz : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ d → z y-z x ≤ L*(y-x)) :
    ∃ t ∈ Icc 0 d, z t = s := by
  let S := {x : ℝ | x ∈ Icc 0 d ∧ z x ≤ s}
  have hmem : 0 ∈ S := ⟨⟨le_rfl,hd⟩,h0⟩
  have hb : d ∈ upperBounds S := fun x hx => hx.1.2
  have hbd : BddAbove S := ⟨d,hb⟩
  let u := sSup S
  have hu : 0 ≤ u := le_csSup hbd hmem
  have hv : u ≤ d := csSup_le ⟨0,hmem⟩ hb
  refine ⟨u,⟨hu,hv⟩,le_antisymm ?_ ?_⟩
  · by_contra! he
    have ht : u-(z u-s)/L < u := sub_lt_self _ (div_pos (by linarith) hL)
    obtain ⟨x,hx,hxx⟩ := exists_lt_of_lt_csSup ⟨0,hmem⟩ ht
    have hxu : x ≤ u := le_csSup hbd hx
    have he' := (lt_div_iff₀ hL).mp (show u-x < (z u-s)/L by linarith)
    linarith [hz x u hx.1.1 hxu hv,hx.2]
  by_contra! he
  have hud : u < d := lt_of_le_of_ne hv (fun h => he.not_ge (h ▸ h1))
  let y := min d (u+(s-z u)/L)
  have hxy : u < y := lt_min hud (lt_add_of_pos_right _ (div_pos (by linarith) hL))
  have hyd : y ≤ d := min_le_left _ _
  have hdiff := (le_div_iff₀ hL).mp
    (show y-u ≤ (s-z u)/L by linarith [show y ≤ u+(s-z u)/L from min_le_right _ _])
  have hy : y ∈ S := ⟨⟨hu.trans hxy.le,hyd⟩,by linarith [hz u y hu hxy.le hyd]⟩
  exact hxy.not_ge (le_csSup hbd hy)

def head (T : Journey euclidean P Q d) (ht : t ∈ Icc 0 d) : Journey euclidean P (T.go t) t :=
  ⟨T.go,ht.1,T.start,rfl,T.inside,T.speed⟩

def tail (T : Journey euclidean P Q d) (ht : t ∈ Icc 0 d) :
    Journey euclidean (T.go t) Q (d-t) where
  go x := T.go (t+x)
  nonneg := sub_nonneg.mpr ht.2
  start := by simp
  stop := by rw [add_sub_cancel,T.stop]
  inside _ := T.inside _
  speed x y h := by
    simpa only [add_sub_add_left_eq_sub] using T.speed (t+x) (t+y) (by linarith)

def saves (T : Journey euclidean p q d) (f : Plane → ℝ) (L s : ℝ) : Prop :=
  Account (f ∘ T.go) 0 d ((L*d+f p-f q)/2-s)

theorem free_leg (T : Journey euclidean p q d) (hc : SlopeCap f L) :
    saves T f L 0 := by
  refine ⟨fun x => (L*x-f (T.go x))/2,?_,?_⟩
  · simp only [T.start,T.stop]
    linarith
  intro x y _ hxy _
  have h := abs_le.mp ((hc.2 _ (T.inside x) _ (T.inside y)).trans
    (mul_le_mul_of_nonneg_left (T.speed _ _ hxy) hc.1))
  simp only [Function.comp_apply]
  constructor <;> linarith [h.1,h.2]

theorem saves.add {T : Journey euclidean p q d} {U : Journey euclidean q v r} {s' : ℝ}
    (hT : saves T f L s) (hU : saves U f L s') :
    saves (T.join U) f L (s+s') := by
  unfold saves at *
  exact (combine (T:=T) (U:=U) hT hU).bigger (by linarith)

end Splice

end Sharp
end Grooves
