import Detours.Ridge

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour


open Water.Last Real
namespace Ridge

variable {w : ℝ → ℝ}

def arm (w : ℝ → ℝ) := (fun y => (centre w y,y)) '' Ioc (0:ℝ) 1

theorem pre (hw : Works w) : IsPreconnected (arm w) :=
  isPreconnected_Ioc.image _ ((show ContinuousOn (centre w) (Ioc 0 1) from
    fun _ hy => (hw.cont _ hy.1).continuousWithinAt).prodMk continuousOn_id)

theorem touches (w : ℝ → ℝ) : IsCompact (closure (arm w)) ∧
    (bar ∩ closure (arm w)).Nonempty := by
  have hi : arm w ⊆ times ×ˢ Icc (0:ℝ) 1 := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨either_bounded (east_bdd (w y) y),hy.1.le,hy.2⟩
  have hc := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure
    (closure_minimal hi (isClosed_Icc.prod isClosed_Icc))
  refine ⟨hc,?_⟩
  have hs : Ioc (0:ℝ) 1 ⊆ Prod.snd '' closure (arm w) := fun t ht =>
    ⟨_,subset_closure ⟨t,ht,rfl⟩,rfl⟩
  have he := closure_minimal hs (hc.image continuous_snd).isClosed
  rw [closure_Ioc zero_ne_one] at he
  obtain ⟨⟨x,y⟩,hz,hy⟩ := he (left_mem_Icc.mpr zero_le_one)
  change y = 0 at hy
  subst y
  exact ⟨(x,0),⟨x,(closure_minimal hi (isClosed_Icc.prod isClosed_Icc) hz).1,rfl⟩,hz⟩


theorem continuum (hw : Works w) : link (base w) 400 := by
  have ha : Continuous (fun y => (west y,y)) := by unfold west;fun_prop
  have hb : Continuous (fun x : ℝ => (x,(0:ℝ))) := by fun_prop
  have h₀ : (0,0) ∈ leftArm := ⟨0,by norm_num,by simp [west]⟩
  have h₁ : (0,0) ∈ bar := ⟨0,by norm_num [times],rfl⟩
  have hc : IsPreconnected (leftArm ∪ bar) :=
    IsPreconnected.union _ h₀ h₁ (isPreconnected_Icc.image _ ha.continuousOn)
      (isPreconnected_Icc.image _ hb.continuousOn)
  obtain ⟨hk,b,hb',he⟩ := touches w
  have hs : IsClosed {p ∈ frame | 400 ≤ base w p} :=
    frame_compact.isClosed.isClosed_le continuousOn_const hw.smooth.continuous.continuousOn
  refine ⟨leftArm ∪ bar ∪ closure (arm w),
    ((isCompact_Icc.image ha).union (isCompact_Icc.image hb)).union hk,
    IsPreconnected.union b (Or.inr hb') he hc (pre hw).closure,
    Or.inl (Or.inl ⟨-1,by norm_num,by simp⟩),Or.inr (subset_closure ⟨1,by norm_num,by simp [centre]⟩),
    union_subset (union_subset ?_ ?_) (closure_minimal ?_ hs)⟩
  · rintro _ ⟨y,hy,rfl⟩
    refine ⟨in_square (west_in _) ⟨by linarith [hy.1],by linarith [hy.2]⟩,?_⟩
    unfold base
    rw [west_top _ hy.2]
    exact bridge ⟨hy.1,by linarith [hy.2]⟩
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨in_square ⟨by linarith [hx.1],by linarith [hx.2]⟩ (by norm_num [strip]),?_⟩
    unfold base
    rw [left_side _ _ le_rfl,pass_row,taper_full ((abs_le.mpr hx).trans (by norm_num))]
    simp [factor]
  rintro _ ⟨y,hy,rfl⟩
  refine ⟨in_square (east_in (w y) y) ⟨by linarith [hy.1],by linarith [hy.2]⟩,?_⟩
  change 400 ≤ raw (w y) (east (w y) y,y)
  rw [east_top _ hy.1.le]
  exact bridge ⟨by linarith [hy.1],hy.2⟩

theorem cap {r : ℝ} (hr : r ∈ floors (base w)) : r ≤ 400 := by
  obtain ⟨X,Y,hw,hg⟩ := hr
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) hw.2.1
    (show (0:ℝ) ∈ Icc (Y (-1)) (Y 1) by rw [hw.2.2.2.1,hw.2.2.2.2.2.1];norm_num)
  exact ((hg t ht).trans (below (w (Y t)) _ (hw.2.2.2.2.2.2 _ ht).2)).trans_eq (by rw [he,pass_row])

theorem pass (hw : Works w) : bestPass (base w) = 400 := by
  apply le_antisymm (csSup_le (floors_nonempty (admissible hw)) fun _ h => cap h)
  by_contra! h
  obtain ⟨a,ha,hb⟩ := exists_between h
  exact ha.not_ge (le_csSup (floors_bdd _) (less (admissible hw) (by norm_num) (continuum hw) hb))


def Oscillates (w : ℝ → ℝ) : Prop := ∀ b > 0,
  (∃ y ∈ Ioc (0:ℝ) b, centre w y = 1/8) ∧
  (∃ y ∈ Ioc (0:ℝ) b, centre w y = -(1/8))

theorem no_walk (ho : Oscillates w) : 400 ∉ floors (base w) := by
  rintro ⟨X,Y,hw,hf⟩
  obtain ⟨c,b,hb,h⟩ := last_visit hw (by norm_num : (0:ℝ)<1/16)
  have hv (r : ℝ) (hr : r ∈ Ioc (0:ℝ) b) : |centre w r-c| < 1/8 := by
    obtain ⟨t,ht,rfl,hx⟩ := h r hr
    have hy := trap (u := w (Y t)) ⟨hr.1,(hw.2.2.2.2.2.2 t ht).2.2⟩ (hf t ht)
    unfold centre
    rw [abs_lt] at hx hy ⊢
    constructor <;> linarith
  obtain ⟨⟨a,ha,hA⟩,⟨d,hd,hD⟩⟩ := ho b hb
  have hp := abs_lt.mp (hv a ha)
  have hn := abs_lt.mp (hv d hd)
  linarith [hp.2,hn.1]

theorem outcome (hw : Works w) (ho : Oscillates w) : alternatives (base w) 1 := by
  apply complete (admissible hw) (continuum hw) (pass hw)
  have hf : ¬ feasible (base w) 400 := by
    intro h
    apply no_walk ho
    convert walk_floor (admissible hw) h using 1
    norm_num
  simp [no_walk ho,hf]

end Ridge
end Detours
