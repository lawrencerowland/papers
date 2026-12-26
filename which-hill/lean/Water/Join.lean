import Water.Bends
import Water.Walk

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Last
open Paired Paired.Sard

local notation "S" => Real.smoothTransition

variable {u v x y z : ℝ}

/-! First prove connectivity at the limiting level. Nothing in this
argument supplies a path at that level. Below it we use an open set. -/

def link (g : Plane → ℝ) (r : ℝ) := ∃ K : Set Plane, IsCompact K ∧ IsPreconnected K ∧
  (-1,-1) ∈ K ∧ (1,1) ∈ K ∧ K ⊆ {p ∈ frame | r ≤ g p}

theorem less {g : Plane → ℝ} (hg : Admissible g) {r a : ℝ} (hr : 0 < r) (hc : link g r)
    (ha : a < r) : a ∈ floors g := by
  obtain ⟨K,_,hk,hA,hB,hhi⟩ := hc
  let U := {z ∈ Sard.inner | a < g z}
  have ho : IsOpen U := inner_open.inter (isOpen_lt continuous_const hg.smooth.continuous)
  have hi : K ⊆ U := by
    intro z hz
    obtain ⟨hf,ht⟩ := hhi hz
    exact ⟨by_contra fun he => (hr.trans_le ht).ne (hg.rim _ hf he).symm,ha.trans_le ht⟩
  have hs := hk.subset_connectedComponentIn hA hi
  have hp : IsPathConnected (connectedComponentIn U (-1,-1)) :=
    ho.connectedComponentIn.isConnected_iff_isPathConnected.mp
      ⟨⟨_,hs hA⟩,isPreconnected_connectedComponentIn⟩
  obtain ⟨γ,hγ⟩ := hp.joinedIn _ (hs hA) _ (hs hB)
  have hx (t : unitInterval) : γ t ∈ U := connectedComponentIn_subset _ _ (hγ t)
  have hd : Continuous clockDisc := continuous_projIcc.comp (show Continuous
    (fun t : ℝ => (t+1)/2) by fun_prop)
  let F := γ ∘ clockDisc
  have hF : Continuous F := γ.continuous.comp hd
  have h₀ : F (-1) = (-1,-1) := by simp [F]
  have h₁ : F 1 = (1,1) := by simp [F]
  refine ⟨fun t => (F t).1,fun t => (F t).2,⟨hF.fst.continuousOn,hF.snd.continuousOn,
    congrArg Prod.fst h₀,congrArg Prod.snd h₀,congrArg Prod.fst h₁,congrArg Prod.snd h₁,fun t _ => ?_⟩,fun t _ => (hx (clockDisc t)).2.le⟩
  have hs' := inner_sub (hx (clockDisc t)).1
  rw [← square_eq] at hs'
  exact hs'

def leftArm := (fun y => (west y,y)) '' Icc (-1:ℝ) 0
def bar := (fun x : ℝ => (x,(0:ℝ))) '' times
def rightArm (u : ℝ) := (fun y => (east u y,y)) '' Ioc (0:ℝ) 1

theorem right_pre (u : ℝ) : IsPreconnected (rightArm u) :=
  isPreconnected_Ioc.image _ ((show ContinuousOn (east u) (Ioc 0 1) from
    fun _ hy => (east_cont u hy.1).continuousWithinAt).prodMk continuousOn_id)

theorem either_bounded (hx : |x| ≤ 1) : x ∈ times := abs_le.mp hx

theorem cluster (u : ℝ) : IsCompact (closure (rightArm u)) ∧
    (bar ∩ closure (rightArm u)).Nonempty := by
  have hi : rightArm u ⊆ times ×ˢ Icc (0:ℝ) 1 := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨either_bounded (east_bdd _ _),hy.1.le,hy.2⟩
  have hc := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure
    (closure_minimal hi (isClosed_Icc.prod isClosed_Icc))
  refine ⟨hc,?_⟩
  have hs : Ioc (0:ℝ) 1 ⊆ Prod.snd '' closure (rightArm u) := fun t ht =>
    ⟨_,subset_closure ⟨t,ht,rfl⟩,rfl⟩
  have he := closure_minimal hs (hc.image continuous_snd).isClosed
  rw [closure_Ioc zero_ne_one] at he
  obtain ⟨⟨x,y⟩,hz,hy⟩ := he (left_mem_Icc.mpr zero_le_one)
  change y = 0 at hy
  subst y
  exact ⟨(x,0),⟨x,(closure_minimal hi (isClosed_Icc.prod isClosed_Icc) hz).1,rfl⟩,hz⟩


theorem no_gap (u : ℝ) : link (raw u) 400 := by
  have ha : Continuous (fun y => (west y,y)) := by unfold west;fun_prop
  have hb : Continuous (fun x : ℝ => (x,(0:ℝ))) := by fun_prop
  have h₀ : (0,0) ∈ leftArm := ⟨0,by norm_num,by simp [west]⟩
  have h₁ : (0,0) ∈ bar := ⟨0,by norm_num [times],rfl⟩
  have hc : IsPreconnected (leftArm ∪ bar) :=
    IsPreconnected.union _ h₀ h₁ (isPreconnected_Icc.image _ ha.continuousOn)
      (isPreconnected_Icc.image _ hb.continuousOn)
  obtain ⟨hk,b,hb',he⟩ := cluster u
  have hs : IsClosed {p ∈ frame | 400 ≤ raw u p} :=
    frame_compact.isClosed.isClosed_le continuousOn_const (smooth u).continuous.continuousOn
  refine ⟨leftArm ∪ bar ∪ closure (rightArm u),
    ((isCompact_Icc.image ha).union (isCompact_Icc.image hb)).union hk,
    IsPreconnected.union b (Or.inr hb') he hc (right_pre u).closure,
    Or.inl (Or.inl ⟨-1,by norm_num,by simp⟩),Or.inr (subset_closure ⟨1,by norm_num,by simp⟩),
    union_subset (union_subset ?_ ?_) (closure_minimal ?_ hs)⟩
  · rintro _ ⟨y,hy,rfl⟩
    refine ⟨in_square (west_in _) ⟨by linarith [hy.1],by linarith [hy.2]⟩,?_⟩
    rw [west_top u hy.2]
    exact bridge ⟨hy.1,by linarith [hy.2]⟩
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨in_square ⟨by linarith [hx.1],by linarith [hx.2]⟩ (by norm_num [strip]),?_⟩
    rw [left_side _ _ le_rfl,pass_row,taper_full ((abs_le.mpr hx).trans (by norm_num))]
    simp [factor]
  rintro _ ⟨y,hy,rfl⟩
  refine ⟨in_square (east_in _ _) ⟨by linarith [hy.1],by linarith [hy.2]⟩,?_⟩
  rw [east_top u hy.1.le]
  exact bridge ⟨by linarith [hy.1],hy.2⟩

theorem floor_le {r : ℝ} (hr : r ∈ floors (raw u)) : r ≤ 400 := by
  obtain ⟨X,Y,hw,hg⟩ := hr
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) hw.2.1
    (show (0:ℝ) ∈ Icc (Y (-1)) (Y 1) by rw [hw.2.2.2.1,hw.2.2.2.2.2.1];norm_num)
  exact ((hg t ht).trans (below u _ (hw.2.2.2.2.2.2 _ ht).2)).trans_eq (by rw [he,pass_row])

theorem same_pass (u : ℝ) : bestPass (raw u) = 400 := by
  apply le_antisymm (csSup_le (floors_nonempty (valid u)) fun _ h => floor_le h)
  by_contra! h
  obtain ⟨a,ha,hb⟩ := exists_between h
  exact ha.not_ge (le_csSup (floors_bdd _) (less (valid u) (by norm_num) (no_gap u) hb))

end Water.Last
