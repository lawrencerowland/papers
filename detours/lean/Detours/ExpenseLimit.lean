import Detours.Expense

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Descent

variable {B d : ℝ} {f : Plane → ℝ}

abbrev Register (B : ℝ) := ℝ × ((ℝ → frame) × (ℝ → Icc 0 B))

def consistent (f : Plane → ℝ) (w : Register B) :=
  0 ≤ w.1 ∧ (w.2.1 0).val = P ∧
  (∀ s t, span (w.2.1 s) (w.2.1 t) ≤ |s-t|) ∧
  (∀ s, span (w.2.1 s) Q ≤ |s-w.1|) ∧
  (∀ s, ∀ t : Ici s, (w.2.2 s).val ≤ (w.2.2 t).val ∧
    f (w.2.1 s) - f (w.2.1 t) ≤ (w.2.2 t).val - (w.2.2 s).val)

theorem consistent_closed (hf : Continuous f) :
    IsClosed {w : Register B | consistent f w} := by
  have ev (s : ℝ) : Continuous (fun w : Register B => (w.2.1 s).val) :=
    continuous_subtype_val.comp ((continuous_apply s).comp continuous_snd.fst)
  have cc (s : ℝ) : Continuous (fun w : Register B => (w.2.2 s).val) :=
    continuous_subtype_val.comp ((continuous_apply s).comp continuous_snd.snd)
  unfold consistent
  simp only [setOf_and,setOf_forall]
  refine (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_eq (ev 0) continuous_const).inter
    ((isClosed_iInter fun s => isClosed_iInter fun t => isClosed_le ?_ continuous_const).inter
    ((isClosed_iInter fun s => isClosed_le ?_ ?_).inter
     (isClosed_iInter fun s => isClosed_iInter fun t =>
       (isClosed_le (cc s) (cc t)).inter
         (isClosed_le ((hf.comp (ev s)).sub (hf.comp (ev t))) ((cc t).sub (cc s)))))))
  · unfold span
    exact (((ev s).fst.sub (ev t).fst).abs).add (((ev s).snd.sub (ev t).snd).abs)
  · unfold span
    exact (((ev s).fst.sub continuous_const).abs).add (((ev s).snd.sub continuous_const).abs)
  fun_prop

theorem records (f : Plane → ℝ) (B : ℝ) :
    {d | Can f P Q d B} = Prod.fst '' {w : Register B | consistent f w} := by
  ext d
  constructor
  · rintro ⟨T,c,hb,hc⟩
    let u : ℝ → ℝ := fun s => projIcc 0 d T.nonneg s
    have hu (s : ℝ) : u s ∈ Icc (0:ℝ) d := (projIcc 0 d T.nonneg s).property
    have hz : u 0 = 0 := by simp [u,projIcc,T.nonneg]
    have he : u d = d := by simp [u,projIcc,T.nonneg]
    have hl (s t) : |u s-u t| ≤ |s-t| := by
      have h := (LipschitzWith.projIcc T.nonneg).dist_le_mul s t
      rwa [Subtype.dist_eq,Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul] at h
    have hcost (s) : c (u s) - c 0 ∈ Icc 0 B :=
      ⟨sub_nonneg.mpr (hc 0 _ le_rfl (hu s).1 (hu s).2).1,
        (sub_le_sub (hc _ _ (hu s).1 (hu s).2 le_rfl).1 (le_refl (c 0))).trans hb⟩
    refine ⟨(d,fun s => ⟨T.go (u s),(T.inside _).1⟩,fun s => ⟨_,hcost s⟩),
      ⟨T.nonneg,?_,fun s t => (T.bound _ _).trans (hl s t),?_,?_⟩,rfl⟩
    · exact (congrArg T.go hz).trans T.start
    · intro s
      simpa only [he,T.stop] using (T.bound _ _).trans (hl s d)
    intro s t
    have ht : u s ≤ u t := monotone_projIcc T.nonneg t.property
    obtain ⟨h1,h2⟩ := hc _ _ (hu s).1 ht (hu t).2
    exact ⟨sub_le_sub h1 (le_refl (c 0)),by
      change f (T.go (u s)) - f (T.go (u t)) ≤ c (u t) - c 0 - (c (u s) - c 0)
      rw [sub_sub_sub_cancel_right];exact h2⟩
  rintro ⟨⟨y,Z,c⟩,⟨hd,hp,hm,he,hc⟩,rfl⟩
  refine ⟨⟨fun t => (Z t).val,hd,hp,?_,fun t => ⟨(Z t).property,le_rfl⟩,?_⟩,
    fun t => (c t).val,?_,fun s t _ h _ => hc s ⟨t,h⟩⟩
  · have h := he y
    change span (Z y) Q ≤ |y-y| at h
    rw [sub_self,abs_zero] at h
    exact span_zero.mp (h.antisymm (span_nn _ _))
  · intro s t ht
    exact (hm s t).trans_eq (by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht)])
  exact (sub_le_self _ (c 0).property.1).trans (c y).property.2

theorem minimizer (hf : Continuous f) (he : ∃ e, Can f P Q e B) :
    ∃ d, Can f P Q d B ∧ Shortest f d B := by
  haveI : CompactSpace frame := isCompact_iff_compactSpace.mp frame_compact
  have hc : IsClosed {d | Can f P Q d B} := by
    rw [records]
    exact isClosedMap_fst_of_compactSpace _ (consistent_closed hf)
  have hs := hc.isLeast_csInf he ⟨0,fun _ ⟨T,_⟩ => T.nonneg⟩
  exact ⟨_,hs.1,fun _ h => hs.2 h⟩

end Descent
end Detours
