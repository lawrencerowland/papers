import Detours.Place

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour


open Real Ridge
namespace Waves

open Water.Last Water.Wrap Water.Spiral
namespace Route

local notation "S" => Real.smoothTransition
variable {N : Plan} {δ : ℝ} {p : Plane} {x y : ℝ}

def high (N : Plan) (δ : ℝ) := Water.Detour.dry (mountain N) (400-δ)
def line (N : Plan) := dial (frequency N)

theorem stands (hp : p ∈ frame) (hf : 400-δ ≤ base (line N) p) :
    place p ∈ high N δ := by
  have ht := place_ok p
  refine ⟨wrap.flip.into (across.flip.into hp),?_⟩
  change 400 - δ ≤ base (line N) (across.map (wrap.map (place p)))
  rwa [ht]

theorem on_crest (N : Plan) (hy : y ∈ Icc (0:ℝ) 1) (hd : 0 ≤ δ) :
    place (centre (line N) y,y) ∈ high N δ := by
  refine stands (in_square (east_in _ _) ⟨by linarith [hy.1],by linarith [hy.2]⟩) ?_
  change 400 - δ ≤ raw (line N y) (east (line N y) y,y)
  rw [east_top _ hy.1]
  exact (sub_le_self _ hd).trans (bridge ⟨by linarith [hy.1],hy.2⟩)

theorem start (N : Plan) (hd : 0 ≤ δ) :
    Nonempty (Trip (high N δ) P (0,0) 132) := by
  let g := fun y => (west y,y)
  let v := fun y => 2*(west y+y) - 8*turnAt (g y)
  have hc : Continuous g := by unfold g west;fun_prop
  have hr := turn_cont
  have hv : Continuous v := by unfold v west;fun_prop (disch := assumption)
  have hf (y) (hy : y ∈ Icc (-1:ℝ) 0) : place (g y) ∈ high N δ := by
    refine stands (in_square (west_in _) ⟨by linarith [hy.1],by linarith [hy.2]⟩) ?_
    change 400-δ ≤ raw (line N y) (west y,y)
    rw [west_top _ hy.2]
    exact (sub_le_self _ hd).trans (bridge ⟨hy.1,by linarith [hy.2]⟩)
  have hs (s) (hs : s ∈ Icc (-1:ℝ) 0) (t) (ht : t ∈ Icc (-1:ℝ) 0)
      (h : s ≤ t) : span (place (g s)) (place (g t)) ≤ v t-v s := by
    have hw : west s ≤ west t :=
      neg_le_neg (smoothTransition.monotone (by linarith : -2*t ≤ -2*s))
    have hn : west t ≤ 0 := neg_nonpos.mpr (smoothTransition.nonneg _)
    have hu : turnAt (g t) ≤ turnAt (g s) := by
      apply turn_le
      unfold g
      dsimp
      nlinarith [ht.2]
    have hb : |(g t).1|+|(g t).2| ≤ 2 := add_le_add (west_bdd t)
      (abs_le.mpr ⟨ht.1,by linarith [ht.2]⟩) |>.trans (by norm_num)
    apply (place_span _ _ hb).trans
    have he : span (g s) (g t) = -(west s-west t) - (s-t) := by
      unfold span g
      dsimp
      rw [abs_of_nonpos (sub_nonpos.mpr hw),abs_of_nonpos (sub_nonpos.mpr h)];ring
    rw [he,abs_of_nonneg (sub_nonneg.mpr hu)]
    unfold v
    linarith
  have ht := Water.Detour.clock (by norm_num : (-1:ℝ) ≤ 0) hf hv.continuousOn hs
  have ep : place (g (-1)) = P := by
    have e : g (-1) = P := by simp [g,P]
    rw [e,place]
    have h : across.map.symm P = P := across.flip.left
    rw [h];exact wrap.flip.left
  have ez : place (g 0) = (0,0) := by
    have e : g 0 = (0,0) := by simp [g,west]
    rw [e]
    exact core (by norm_num) (by norm_num)
  rw [ep,ez] at ht
  apply slow ht.some
  unfold v
  have h0 : west 0 = 0 := by simp [west]
  rw [h0,west_mark]
  linarith [(turn_bounds (g 0)).1,(turn_bounds (g (-1))).2,Real.pi_le_four]

theorem finish (N : Plan) (hd : 0 ≤ δ) :
    Nonempty (Trip (high N δ) (1/64,0) Q 132) := by
  let g := fun y => (S (2*y-1),y)
  let v := fun y => 2*(S (2*y-1)+y) + 8*turnAt (g y)
  have hc : Continuous g := by unfold g;fun_prop
  have hr := turn_cont
  have hv : Continuous v := by unfold v;fun_prop (disch := assumption)
  have hf (y) (hy : y ∈ Icc (1/64:ℝ) 1) : place (g y) ∈ high N δ := by
    have hh := on_crest N (show y ∈ Icc (0:ℝ) 1 from ⟨by linarith [hy.1],hy.2⟩) hd
    rwa [centre,east_fixed _ hy.1] at hh
  have hs (s) (hs : s ∈ Icc (1/64:ℝ) 1) (t) (ht : t ∈ Icc (1/64:ℝ) 1)
      (h : s ≤ t) : span (place (g s)) (place (g t)) ≤ v t-v s := by
    have hw := smoothTransition.monotone (by linarith : 2*s-1 ≤ 2*t-1)
    have hn := smoothTransition.nonneg (2*s-1)
    have hu : turnAt (g s) ≤ turnAt (g t) := by
      apply turn_le
      unfold g
      dsimp
      nlinarith [hs.1]
    have hb : |(g t).1|+|(g t).2| ≤ 2 := by
      unfold g
      dsimp
      rw [abs_of_nonneg (smoothTransition.nonneg _),abs_of_nonneg (by linarith [ht.1] : 0 ≤ t)]
      linarith [smoothTransition.le_one (2*t-1),ht.2]
    apply (place_span _ _ hb).trans
    have he : span (g s) (g t) = -(S (2*s-1)-S (2*t-1)) - (s-t) := by
      unfold span g
      dsimp
      rw [abs_of_nonpos (sub_nonpos.mpr hw),abs_of_nonpos (sub_nonpos.mpr h)];ring
    rw [he,abs_of_nonpos (sub_nonpos.mpr hu)]
    unfold v
    linarith
  have ht := Water.Detour.clock (by norm_num : (1/64:ℝ) ≤ 1) hf hv.continuousOn hs
  have eq : place (g 1) = Q := by
    have e : g 1 = Q := by norm_num [g,Q]
    rw [e,place]
    have h : across.map.symm Q = Q := across.flip.right
    rw [h];exact wrap.flip.right
  have ez : place (g (1/64)) = (1/64,0) := by
    have e : g (1/64) = (0,1/64) := by
      unfold g
      rw [smoothTransition.zero_of_nonpos (by norm_num : 2*((1:ℝ)/64)-1 ≤ 0)]
    rw [e]
    exact core (by norm_num) (by norm_num)
  rw [ez,eq] at ht
  apply slow ht.some
  unfold v
  rw [smoothTransition.zero_of_nonpos (by norm_num : 2*((1:ℝ)/64)-1 ≤ 0),
    smoothTransition.one_of_one_le (by norm_num : (1:ℝ) ≤ 2*1-1)]
  linarith [(turn_bounds (g (1/64))).1,(turn_bounds (g 1)).2,Real.pi_le_four]

end Route
end Waves
end Detours
