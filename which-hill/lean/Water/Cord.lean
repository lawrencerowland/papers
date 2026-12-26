import Water.Flank

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water
open Paired Paired.Sard Last

namespace RowLaw
variable {u v : RowLaw} {x y z : ℝ}

def thread (u : RowLaw) := (fun y => (u.centre y,y)) '' Ioc (0:ℝ) 1

theorem right_pre (u : RowLaw) : IsPreconnected (thread u) :=
  isPreconnected_Ioc.image _ ((show ContinuousOn (u.centre) (Ioc 0 1) from
    fun _ hy => ((centre_limit u _ hy.1.ne').continuousAt).continuousWithinAt).prodMk continuousOn_id)

theorem cluster (u : RowLaw) : IsCompact (closure (thread u)) ∧
    (bar ∩ closure (thread u)).Nonempty := by
  have hi : thread u ⊆ times ×ˢ Icc (0:ℝ) 1 := by
    rintro _ ⟨y,hy,rfl⟩
    simp only [← row]
    exact ⟨either_bounded (east_bdd _ _),hy.1.le,hy.2⟩
  have hc := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure
    (closure_minimal hi (isClosed_Icc.prod isClosed_Icc))
  refine ⟨hc,?_⟩
  have hs : Ioc (0:ℝ) 1 ⊆ Prod.snd '' closure (thread u) := fun t ht =>
    ⟨_,subset_closure ⟨t,ht,rfl⟩,rfl⟩
  have he := closure_minimal hs (hc.image continuous_snd).isClosed
  rw [closure_Ioc zero_ne_one] at he
  obtain ⟨⟨x,y⟩,hz,hy⟩ := he (left_mem_Icc.mpr zero_le_one)
  change y = 0 at hy
  subst y
  exact ⟨(x,0),⟨x,(closure_minimal hi (isClosed_Icc.prod isClosed_Icc) hz).1,rfl⟩,hz⟩


theorem no_gap (u : RowLaw) : link (bank u) 400 := by
  have ha : Continuous (fun y => (west y,y)) := by unfold west;fun_prop
  have hb : Continuous (fun x : ℝ => (x,(0:ℝ))) := by fun_prop
  have h₀ : (0,0) ∈ leftArm := ⟨0,by norm_num,by simp [west]⟩
  have h₁ : (0,0) ∈ bar := ⟨0,by norm_num [times],rfl⟩
  have hc : IsPreconnected (leftArm ∪ bar) :=
    IsPreconnected.union _ h₀ h₁ (isPreconnected_Icc.image _ ha.continuousOn)
      (isPreconnected_Icc.image _ hb.continuousOn)
  obtain ⟨hk,b,hb',he⟩ := cluster u
  have hs : IsClosed {p ∈ frame | 400 ≤ bank u p} :=
    frame_compact.isClosed.isClosed_le continuousOn_const (smooth u).continuous.continuousOn
  refine ⟨leftArm ∪ bar ∪ closure (thread u),
    ((isCompact_Icc.image ha).union (isCompact_Icc.image hb)).union hk,
    IsPreconnected.union b (Or.inr hb') he hc (right_pre u).closure,
    Or.inl (Or.inl ⟨-1,by norm_num,by simp⟩),Or.inr (subset_closure ⟨1,by norm_num,by simp [← row]⟩),
    union_subset (union_subset ?_ ?_) (closure_minimal ?_ hs)⟩
  · rintro _ ⟨y,hy,rfl⟩
    refine ⟨in_square (west_in _) ⟨by linarith [hy.1],by linarith [hy.2]⟩,?_⟩
    rw [bank,west_top _ hy.2]
    exact bridge ⟨hy.1,by linarith [hy.2]⟩
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨in_square ⟨by linarith [hx.1],by linarith [hx.2]⟩ (by norm_num [strip]),?_⟩
    rw [bank,left_side _ _ le_rfl,pass_row,taper_full ((abs_le.mpr hx).trans (by norm_num))]
    simp [factor]
  rintro _ ⟨y,hy,rfl⟩
  simp only [← row]
  refine ⟨in_square (east_in _ _) ⟨by linarith [hy.1],by linarith [hy.2]⟩,?_⟩
  rw [bank,east_top _ hy.1.le]
  exact bridge ⟨by linarith [hy.1],hy.2⟩

theorem floor_le {r : ℝ} (hr : r ∈ floors (bank u)) : r ≤ 400 := by
  obtain ⟨X,Y,hw,hg⟩ := hr
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) hw.2.1
    (show (0:ℝ) ∈ Icc (Y (-1)) (Y 1) by rw [hw.2.2.2.1,hw.2.2.2.2.2.1];norm_num)
  exact ((hg t ht).trans (below (u.setting (Y t)) _ (hw.2.2.2.2.2.2 _ ht).2)).trans_eq (by rw [he,pass_row])

theorem same_pass (u : RowLaw) : bestPass (bank u) = 400 := by
  apply le_antisymm (csSup_le (floors_nonempty (valid u)) fun _ h => floor_le h)
  by_contra! h
  obtain ⟨a,ha,hb⟩ := exists_between h
  exact ha.not_ge (le_csSup (floors_bdd _) (less (valid u) (by norm_num) (no_gap u) hb))


end RowLaw
end Water
