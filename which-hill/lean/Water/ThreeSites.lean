import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Real.Pi.Bounds
import Water.PickPair

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
namespace Survey
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}

variable {i j h w M : ℝ}

/-! The first mark now costs only the exclusion of small arcs near
sine zeros. Make two of the three new replies constant. The remaining
column repeats, exactly as in the earlier change-of-variables argument. -/

def steepEnough (M : ℝ) := ∀ k ≥ M, ∀ u ∈ zone, 0.02 < |cos (k*u)| →
  10000 ≤ |steep k u|

theorem wide_repeat {D F : Set ℝ} (hM : 1000000 ≤ M) (hs : steepEnough M)
    (hp : scarce D 0.00202) (hq : scarce F 0.094) (hk : M ≤ k) :
    ∃ u ∈ zone, u ∉ D ∧ u ∉ F ∧ ∃ v ∈ zone, v ∉ D ∧ v ∉ F ∧
    u ≠ v ∧ Track.wave k u = Track.wave k v := by
  obtain ⟨H,hr,he⟩ := last_arc (hM.trans hk)
  have hm : MeasurableSet (zone \ (D ∪ F ∪ H)) :=
    measurableSet_Icc.diff ((hp.2.1.union hq.2.1).union hr.2.1)
  have hl : 0.001 ≤ volume.real (zone \ (D ∪ F ∪ H)) := by
    have hi := union_subset (union_subset hp.1 hq.1) hr.1
    rw [measureReal_diff hi ((hp.2.1.union hq.2.1).union hr.2.1) (zone_finite Subset.rfl),
      zone,volume_real_Icc,max_eq_left (by norm_num)]
    linarith [hp.2.2,hq.2.2,hr.2.2,measureReal_union_le (μ:=volume) D F,
      measureReal_union_le (μ:=volume) (D ∪ F) H]
  have hi := short_image (k:=k) diff_subset hm hl (fun u hu =>
    hs k hk u hu.1 (he u hu.1 (fun h => hu.2 (Or.inr h))))
  unfold InjOn at hi
  push_neg at hi
  obtain ⟨u,⟨hu,hn⟩,v,⟨hv,ho⟩,heq,hn'⟩ := hi
  simp only [mem_union,not_or] at hn ho
  exact ⟨u,hu,hn.1.1,hn.1.2,v,hv,ho.1.1,ho.1.2,hn',heq⟩

def misses (a b : ℝ) (D : Set ℝ) (p q r : Plane) :=
  ∃ t ∈ Ioo a b, ∃ s ∈ Ioo a b, Compass.index t ∈ zone ∧ Compass.index s ∈ zone ∧
    Compass.index t ∉ D ∧ Compass.index s ∉ D ∧ Compass.index t ≠ Compass.index s ∧
    film t p = film s p ∧ film t q = film s q ∧ film t r = film s r

def quiet (a b : ℝ) (p : Plane) (D : Set ℝ) :=
  ∃ w : ℝ, ∀ t ∈ Ioo a b, Compass.index t ∈ zone → Compass.index t ∉ D → film t p = w

def stable (a b : ℝ) (p : Plane) := p.1 ≤ a ∨ 2*b ≤ p.1

theorem with_pair {D F G : Set ℝ} {p q r : Plane}
    (hM : 1000000 ≤ M) (hs : steepEnough M)
    (ha : 0 < a) (hm : a ≤ M⁻¹) (hw : Room 0 a b)
    (hd : scarce D 0.00202) (hp : quiet a b p F) (hq : quiet a b q G)
    (hr : stable a b r) (hf : scarce (F ∪ G) 0.094) :
    misses a b D p q r := by
  obtain ⟨k,hk,hh⟩ := second_reply (by linarith : 0 < M) ha hm hr
  obtain ⟨u,hu,huD,huF,v,hv,hvD,hvF,hne,he⟩ := wide_repeat hM hs hd hf hk
  obtain ⟨t,ht,hu'⟩ := hw _ hu
  obtain ⟨s,hr',hv'⟩ := hw _ hv
  subst u v
  obtain ⟨_,hf'⟩ := hp
  obtain ⟨_,hg'⟩ := hq
  simp only [mem_union,not_or] at huF hvF
  exact ⟨t,ht,s,hr',hu,hv,huD,hvD,hne,
    (hf' _ ht hu huF.1).trans (hf' _ hr' hv hvF.1).symm,
    (hg' _ ht hu huF.2).trans (hg' _ hr' hv hvF.2).symm,
    hh t ht s hr' hu hv he r.2⟩

theorem three_at_once {D : Set ℝ} {p q r : Plane}
    (hM : 1000000 ≤ M) (hs : steepEnough M)
    (ha : 0 < a) (hm : a ≤ M⁻¹) (hw : Room 0 a b)
    (hd : scarce D 0.00202) (hp : stable a b p) (hq : stable a b q) (hr : stable a b r) :
    misses a b D p q r := by
  have hi := hm.trans (inv_anti₀ (by norm_num : (0:ℝ)<1000000) hM)
  obtain ⟨A,hA,hp'⟩ := first_reply ha hi hp p.2
  obtain ⟨B,hB,hq'⟩ := first_reply ha hi hq q.2
  obtain ⟨C,hC,hr'⟩ := first_reply ha hi hr r.2
  rcases pair_size hA hB hC with h|h|h
  · exact with_pair hM hs ha hm hw hd hp' hq' hr h
  · obtain ⟨t,ht,s,ht',hu,hv,h₁,h₂,h₃,h₄,h₅,h₆⟩ :=
      with_pair (p:=p) (q:=r) hM hs ha hm hw hd hp' hr' hq h
    exact ⟨t,ht,s,ht',hu,hv,h₁,h₂,h₃,h₄,h₆,h₅⟩
  obtain ⟨t,ht,s,ht',hu,hv,h₁,h₂,h₃,h₄,h₅,h₆⟩ :=
    with_pair (p:=q) (q:=r) hM hs ha hm hw hd hq' hr' hp h
  exact ⟨t,ht,s,ht',hu,hv,h₁,h₂,h₃,h₆,h₄,h₅⟩

end Survey
end Water.Track
