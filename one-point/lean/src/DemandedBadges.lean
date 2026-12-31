import NecessaryLimit
/-! A closed working subplan has every badge, including the isolated one. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {K : Set RowState} {s v : Dressed} {i j k n m d t : ℕ} {g h : Hue} {a b : Badge}

def showBadge (x : RowState) : Hue := (x.val 0).2.val
def recordRow (m : ℕ) (x : RowState) := (take m (x.val 0).1.2.1,take m (showBadge x))

theorem showBadge_cont : Continuous showBadge :=
  continuous_subtype_val.comp (continuous_snd.comp
    ((continuous_apply _).comp continuous_subtype_val))

theorem record_cont (m : ℕ) : Continuous (recordRow m) := by
  have b : Continuous (fun x : RowState => (x.val 0).1.2.1) :=
    continuous_fst.comp (continuous_snd.comp (continuous_fst.comp
      ((continuous_apply _).comp continuous_subtype_val)))
  exact ((take_cont _).comp b).prod_mk ((take_cont _).comp showBadge_cont)

theorem badges_return (u : K ⊆ rowSet) (c : Chorus.carries rowStep (rowInit (bare seedLabel)) K)
    (m : ℕ) :
    ∃ d > 0, ∃ g : Hue, ∀ i, ∃ s ∈ dressedRow, rowInit s ∈ K ∧
      take m s.1.2.1 = take m (g + dot i) ∧
      take m s.2.val = take m (badge d (g + dot i)).val := by
  let U := recordRow m ⁻¹' (recordRow m '' K)
  have o : IsOpen U := (isOpen_discrete _).preimage (record_cont m)
  obtain ⟨t,_,l,_,b⟩ := (c.2.2 U o (subset_preimage_image _ _)).late 0
  obtain ⟨F,d,p,f,_,h⟩ := tiles_positive t l (Nat.lt_two_pow t)
  let g := (F (fibreLabel 0)).2.1
  refine ⟨d,p,g,fun i => ?_⟩
  have w : (F (pin i)).2.1 = g + dot i := by
    have r := f.colour (pin i) (fibreLabel 0) rfl
    change (F (pin i)).2.1 - g = dot i - 0 at r
    rw [sub_zero] at r
    exact (sub_eq_iff_eq_add.mp r).trans (add_comm _ _)
  obtain ⟨x,r,e⟩ := b _ (every_pin u c i)
  obtain ⟨s,a,rfl⟩ := u r
  refine ⟨s,a,r,?_⟩
  simp only [recordRow,showBadge,row_advance,Nat.add_zero,sequenceOf,h,printBadge,bare,w,
    Prod.mk.injEq] at e
  exact e

theorem finite_badge (u : K ⊆ rowSet)
    (c : Chorus.carries rowStep (rowInit (bare seedLabel)) K)
    (a : Badge) (n : ℕ) : ∃ x ∈ K, take n (showBadge x) = take n a.val := by
  let b := (Finset.range n).sup reach
  let width := n + b + 2
  obtain ⟨d,p,g,e⟩ := badges_return u c width
  have h := high_resolution (m:=width) (g:=g) p (by dsimp only [width];omega) (fun i => by
    obtain ⟨s,l,_,k,v⟩ := e i
    exact ⟨s,l,k,v⟩)
  have l : n ≤ d := by
    by_contra! r
    have s : reach d ≤ b := Finset.le_sup (f:=reach) (Finset.mem_range.mpr r)
    dsimp only [width] at h
    omega
  obtain ⟨i,_,_,v⟩ := all_badges g a p
  obtain ⟨s,_,k,_,q⟩ := e i
  exact ⟨_,k,(lower (show n ≤ width by dsimp only [width];omega) q).trans (lower l v)⟩

theorem every_badge (u : K ⊆ rowSet)
    (c : Chorus.carries rowStep (rowInit (bare seedLabel)) K) (a : Badge) :
    rowInit (badgeEnd a) ∈ K := by
  by_cases e : a = blankBadge
  · rw [e]
    exact every_limit u c
  choose x m r using finite_badge u c a
  have v : Tendsto (showBadge ∘ x) atTop (𝓝 a.val) := by
    rw [tendsto_pi_nhds]
    intro j
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_gt_atTop j] with n t
    exact (sees _).mp (r n) j t
  have b : a.val ∈ showBadge '' K :=
    (c.1.isCompact.image showBadge_cont).isClosed.mem_of_tendsto v
      (eventually_of_forall fun n => mem_image_of_mem _ (m n))
  obtain ⟨w,g,d⟩ := b
  obtain ⟨s,h,rfl⟩ := u g
  have w : s.2 = a := Subtype.ext d
  have p := h.2.resolve_left (fun z => e (w.symm.trans z))
  rwa [← (show s = badgeEnd a from Prod.ext p w)]
end
end Lens

#print axioms Lens.showBadge_cont
#print axioms Lens.record_cont
#print axioms Lens.badges_return
#print axioms Lens.finite_badge
#print axioms Lens.every_badge
