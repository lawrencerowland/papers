import Detours.Tables
import Mathlib.MeasureTheory.Measure.Support

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Jump

variable {S : Set ℝ} {c z K : ℝ}

/-- A selection of floors may be thin but retains positive Lebesgue
measure in every tail below 400. -/
def retained (S : Set ℝ) := ∀ z < (400:ℝ), 0 < volume (Ioo z 400 ∩ S)

def frequent (S : Set ℝ) (s : ℝ) :=
  ∀ w > s, 0 < volume (Ioo s w ∩ S)

theorem frequent_point (μ : Measure ℝ) [IsFiniteMeasure μ] (hs : retained S) (hz : z < 400) :
    ∃ s ∈ Ioo z (400:ℝ), s ∉ MountainPasses.exceptional μ ∧ frequent S s := by
  let ν : Measure ℝ := volume.restrict S
  let R := ν.support
  let B := {x ∈ R | 𝓝[R ∩ Ioi x] x = ⊥}
  have hc : B.Countable := countable_setOf_isolated_right_within
  have he : ν (MountainPasses.exceptional μ ∪ B) = 0 :=
    Measure.absolutelyContinuous_restrict
      (measure_union_null (MountainPasses.exceptional_null μ) (hc.measure_zero volume))
  have h : 0 < ν (Ioo z 400 \ (MountainPasses.exceptional μ ∪ B)) := by
    rw [measure_diff_null he]
    unfold ν
    rw [Measure.restrict_apply measurableSet_Ioo]
    exact hs z hz
  obtain ⟨s,⟨ha,hb⟩,hr⟩ := Measure.nonempty_inter_support_of_pos h
  refine ⟨s,ha,fun h' => hb (Or.inl h'),?_⟩
  haveI : (𝓝[R ∩ Ioi s] s).NeBot := ⟨fun e => hb (Or.inr ⟨hr,e⟩)⟩
  intro w hw
  have h' : Iio w ∩ (R ∩ Ioi s) ∈ 𝓝[R ∩ Ioi s] s :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hw)) self_mem_nhdsWithin
  obtain ⟨x,hx,hR,hsx⟩ := Filter.nonempty_of_mem h'
  have hp : 0 < ν (Ioo s w) :=
    (Measure.mem_support_iff_forall (μ:=ν) x).mp hR _ (Ioo_mem_nhds hsx hx)
  simpa only [ν,Measure.restrict_apply measurableSet_Ioo] using hp

/-- The two knots sit strictly inside the controlled interval.
On both sides there is positive mass of requested readings. -/
def bracketed (S : Set ℝ) (μ : Measure ℝ) (K z a b : ℝ) :=
  ∃ s t, z < s ∧ s < a ∧ b < t ∧ t < 400 ∧ matchRise μ K s t ∧
    0 < volume (Ioo s a ∩ S) ∧ 0 < volume (Ioo b t ∩ S)

theorem find_room (μ : Measure ℝ) [IsFiniteMeasure μ] (hs : retained S)
    (hz : z < 400) (hk : 0 < K) :
    ∃ a b, z < a ∧ a < b ∧ b < 400 ∧ bracketed S μ K z a b := by
  obtain ⟨s,⟨hzs,hs'⟩,he,h⟩ := frequent_point μ hs (max_lt hz (by norm_num : (200:ℝ)<400))
  obtain ⟨v,hv,hu⟩ := uniform μ ⟨(max_lt_iff.mp hzs).2,hs'⟩ he hk zero_lt_one
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hv hs')
  let ν : Measure ℝ := volume.restrict S
  have hm : 0 < ν (Ioo s t) := by
    unfold ν; rw [Measure.restrict_apply measurableSet_Ioo]; exact h t ht
  obtain ⟨x,⟨hx,hx'⟩,hr⟩ := Measure.nonempty_inter_support_of_pos hm
  obtain ⟨b,hb,hb'⟩ := exists_between hx
  obtain ⟨a,ha,ha'⟩ := exists_between hb
  have hz' := (max_lt_iff.mp hzs).1
  have ht₀ := (lt_min_iff.mp ht').2
  refine ⟨a,b,hz'.trans ha,ha',hb'.trans (hx'.trans ht₀),s,t,hz',ha,hb'.trans hx',
    ht₀,?_,h a ha,?_⟩
  · intro g H hg d hd
    rw [show (2:ℝ)=1+1 by norm_num]
    exact Water.Detour.lower (hu g H hg d hd) (lt_min_iff.mp ht').1.le
  have hp : 0 < ν (Ioo b t) :=
    (Measure.mem_support_iff_forall x).mp hr _ (Ioo_mem_nhds hb' hx')
  simpa only [ν,Measure.restrict_apply measurableSet_Ioo] using hp

/-- Visit each candidate law infinitely often and meet both amplitude bounds. -/
theorem inside_pairs (S : ℕ → Set ℝ) (hS : ∀ i, retained (S i)) (μ : ℕ → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (hc : c < 400) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) :
    ∃ y, y 0 = c ∧ Levels y ∧ (∀ n ≥ 1, 400 - y n < r n) ∧
      ∀ n, bracketed (S (Nat.unpair n).1) (μ (Nat.unpair n).1) (n+1:ℝ) (400-1/((n:ℝ)+1)) (y (2*n+1)) (y (2*n+2)) := by
  let B (n : ℕ) (a b : ℝ) :=
    400-r (2*n+1) < a ∧ 400-r (2*n+2) < a ∧
      bracketed (S (Nat.unpair n).1) (μ (Nat.unpair n).1) (n+1:ℝ) (400-1/((n:ℝ)+1)) a b
  have hb (n : ℕ) (z : ℝ) (hz : z < 400) : ∃ a b, z < a ∧ a < b ∧ b < 400 ∧ B n a b := by
    let w := max (400-1/((n:ℝ)+1)) (max z (max (400-r (2*n+1)) (400-r (2*n+2))))
    have hw : w < 400 := max_lt (sub_lt_self _ (by positivity))
      (max_lt hz (max_lt (sub_lt_self _ (hr _)) (sub_lt_self _ (hr _))))
    obtain ⟨a,b,ha,hb,ht,s,t,hs₀,hh⟩ := find_room (μ (Nat.unpair n).1)
      (hS _) hw (by positivity : (0:ℝ) < n+1)
    unfold w at ha hs₀
    simp only [max_lt_iff] at ha hs₀
    exact ⟨a,b,ha.2.1,hb,ht,ha.2.2.1,ha.2.2.2,s,t,hs₀.1,hh⟩
  obtain ⟨y,hy,H,h⟩ := forms c hc B hb
  refine ⟨y,hy,H,?_,fun n => (h n).2.2⟩
  intro m hm
  obtain ⟨n,rfl|rfl⟩ : ∃ n, m=2*n+1 ∨ m=2*n+2 := ⟨(m-1)/2,by omega⟩
  · linarith [(h n).1]
  linarith [(h n).2.1,H.rise (show 2*n+1<2*n+2 by omega)]

end Jump
end Detours
