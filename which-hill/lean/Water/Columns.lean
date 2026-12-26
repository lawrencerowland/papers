import Water.Warp

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Wrap
open Paired Paired.Sard Paired.Layout

/-! A cancellation in each column. On the changing rows the same affine
function of height is applied to both old hills. Off those rows the two
old observations agree and the two new observations agree. The map
change need not preserve lengths along columns. -/

theorem column_cancel {F G f g Φ : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hp : Continuous Φ)
    (he : ∀ y ∈ strip, (F y = G y ∧ f y = g y) ∨ (F y = Φ (f y) ∧ G y = Φ (g y)))
    (hm : ∀ A : Set ℝ, MeasurableSet A → mass f A (-2) 2 = mass g A (-2) 2)
    (A : Set ℝ) (hA : MeasurableSet A) : mass F A (-2) 2 = mass G A (-2) 2 := by
  let U := strip ∩ F ⁻¹' A
  let V := strip ∩ G ⁻¹' A
  let J := Φ ⁻¹' A
  let X := strip ∩ f ⁻¹' J
  let Y := strip ∩ g ⁻¹' J
  have hJ := hp.measurable hA
  have hX : MeasurableSet X := measurableSet_Icc.inter (hf.measurable hJ)
  have hY : MeasurableSet Y := measurableSet_Icc.inter (hg.measurable hJ)
  have hor : U ∪ Y = V ∪ X := by
    ext y
    simp only [U,V,X,Y,J,mem_union,mem_inter_iff,mem_preimage]
    by_cases hy : y ∈ strip
    · rcases he y hy with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · rw [h₁,h₂]
      rw [h₁,h₂,or_comm]
    simp [hy]
  have hand : U ∩ Y = V ∩ X := by
    ext y
    simp only [U,V,X,Y,J,mem_inter_iff,mem_preimage]
    by_cases hy : y ∈ strip
    · rcases he y hy with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · rw [h₁,h₂]
      rw [h₁,h₂,and_comm]
    simp [hy]
  have hfin : volume Y ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono inter_subset_left) measure_Icc_lt_top).ne
  have hold : volume X = volume Y := hm J hJ
  change volume U = volume V
  apply (ENNReal.add_left_inj hfin).mp
  rw [← measure_union_add_inter U hY,hor,hand,measure_union_add_inter V hX,hold]

variable {S : Set ℝ} (B : Layout S) (s v : S) {x y : ℝ}

def active (y : ℝ) := y ∈ Icc (1/8:ℝ) (29/16) ∧ 1/3 < |y-1|

theorem active_of_change (hy : y ∈ strip) (hn : B.R s y ≠ B.R v y) :
    y ∈ Icc B.a B.d ∧ active y := by
  have ha : B.a ≤ y := by
    by_contra! h
    apply hn
    rcases le_total y (-1) with h1|h1
    · exact ((B.part_near s) ⟨hy.1,h1⟩).symm.trans ((B.part_near v) ⟨hy.1,h1⟩)
    exact ((B.part_slope s) ⟨h1,h.le⟩).symm.trans ((B.part_slope v) ⟨h1,h.le⟩)
  have hd : y ≤ B.d := by
    by_contra! h
    exact hn (((B.part_tail s) ⟨h.le,hy.2⟩).symm.trans ((B.part_tail v) ⟨h.le,hy.2⟩))
  refine ⟨⟨ha,hd⟩,⟨(bounds_a B).trans ha,hd.trans (bounds_d B)⟩,?_⟩
  exact lt_of_not_ge fun he => hn ((B.middle s he).trans (B.middle v he).symm)

def change (B : Layout S) (x h : ℝ) :=
  (1-side x)*h + side x * filled B.k 0 (low B) x

theorem active_narrow (hx : ℝ) (hy : active y) :
    narrow B s (hx,y) = change B hx (B.terrain s (hx,y)) := by
  have ht := track_off (y := y) (by linarith [hy.1.1]) (by linarith [hy.2])
  simp only [narrow,change,B.formula,filled,rowHeight,gate_full hy.1 hy.2.le,ht]
  ring

theorem narrow_region (hy : y ∈ strip) (hn : narrow B s (x,y) ≠ narrow B v (x,y)) :
    |x| < 1/16 ∧ y ∈ Icc B.a B.d ∧ active y := by
  have hR : B.R s y ≠ B.R v y := by
    intro he
    apply hn
    simp only [narrow,rowHeight,he]
  have hr := active_of_change B s v hy hR
  refine ⟨?_,hr⟩
  by_contra! h
  apply hn
  rw [active_narrow B s x hr.2,active_narrow B v x hr.2]
  simp only [change,side_full h,sub_self,zero_mul]

def FixCore (W : Warp) := ∀ x y : ℝ, |x| < 1/16 → active y → W.map (x,y) = (x,y)

variable {W : Warp}

theorem bent_identity (hw : FixCore W) {z : Plane} (hz : z ∈ frame)
    (hne : W.map z ≠ z) : bent B s W z = bent B v W z ∧ narrow B s z = narrow B v z := by
  have h1 := W.into hz
  rw [← square_eq] at hz h1
  constructor
  · by_contra hn
    obtain ⟨hx,_,hy⟩ := narrow_region B s v h1.2 hn
    exact hne (W.map.injective (hw _ _ hx hy))
  by_contra hn
  obtain ⟨hx,_,hy⟩ := narrow_region B s v hz.2 hn
  exact hne (hw _ _ hx hy)

theorem bent_region (hw : FixCore W) {z : Plane} (hz : z ∈ frame)
    (hn : bent B s W z ≠ bent B v W z) :
    W.map z = z ∧ |z.1| < 1/16 ∧ z.2 ∈ Icc B.a B.d ∧ active z.2 := by
  have he : W.map z = z := by
    by_contra h
    exact hn (bent_identity B s v hw hz h).1
  simp only [bent,Function.comp_apply,he] at hn
  rw [← square_eq] at hz
  exact ⟨he,narrow_region B s v hz.2 hn⟩


theorem narrow_columns : Columns (narrow B s) (narrow B v) := by
  intro x hx
  apply column_cancel (B.col_continuous s x) (B.col_continuous v x)
    (Φ := change B x) (by unfold change;fun_prop) _ (B.columns s v x hx)
  intro y hy
  by_cases h : B.R s y = B.R v y
  · left
    simp only [column,narrow,rowHeight,B.formula,h,and_self]
  have ha := (active_of_change B s v hy h).2
  exact Or.inr ⟨active_narrow B s x ha,active_narrow B v x ha⟩

theorem bent_columns (hw : FixCore W) : Columns (bent B s W) (bent B v W) := by
  intro x hx
  apply column_cancel (col_cont (narrow_smooth B s).continuous x)
    (col_cont (narrow_smooth B v).continuous x) continuous_id _
    (narrow_columns B s v x hx)
  intro y hy
  by_cases h : W.map (x,y) = (x,y)
  · right
    simp only [bent,column,Function.comp_apply,h,id,and_self]
  exact Or.inl (bent_identity B s v hw (by rw [← square_eq];exact ⟨hx,hy⟩) h)

end Water.Wrap
