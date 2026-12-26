import Detours.DipChannel
import Detours.Repair

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Descent

open Ridge Waves
open Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

variable {a d δ : ℝ} {N M : Plan}

theorem move_across (hN : N 32 = 1) (he : Agree 2049 N M)
    (hc : Continuous (hills M)) (hd : 0 ≤ δ) (h : δ < slackY)
    (T : Trip (dry (hills N) (400-δ)) P Q d) :
    crosses (hills M) (400-δ) d := by
  obtain ⟨s,hs,hb,h1⟩ := approach T h he hc
  obtain ⟨t,ht,hy,ht',hx,h2⟩ := depart T h he hs.2 hb
  have hys : (T.go s).1 ∈ Icc (0:ℝ) (1/128) :=
    ⟨hb.1.1,hb.1.2.trans (by norm_num [edgeY])⟩
  have hy' : Y (T.go s) ≤ edgeY :=
    (congrArg Prod.fst (upright hb.2 hys)).trans_le hb.1.2
  obtain ⟨r,hr,hm,hz⟩ := central T hN h ht.1 hy' hy
  have hs' : shaft (T.go s).1 (T.go s).2 := ⟨hys,hb.2⟩
  have hq : shaft (T.go t).1 (T.go t).2 := ⟨by rw [ht'];norm_num,hx⟩
  have hl := (along_end hs' (sub_le_self 400 hd) (h1 s (right_mem_Icc.mpr hs.1))
    (hz s (left_mem_Icc.mpr ht.1))).1
  have hu := (along_end hq (sub_le_self 400 hd) (h2 t (left_mem_Icc.mpr ht.2))
    (hz t (right_mem_Icc.mpr ht.1))).2
  have hv := vertical (s := (T.go s).1) (t := (T.go t).1)
    (fun b hb => channel T he hd h ht.1 hy' hy hm hz
      ⟨hys.1.trans hb.1,hb.2.trans_eq ht'⟩) (hys.2.trans_eq ht'.symm)
  have hin := Jump.restrict_to T hs.1 h1
  have hout := Jump.restrict_to T ht.2 h2
  rw [T.start] at hin
  rw [T.stop] at hout
  exact Water.Detour.slow ((((hin.some.join hl.some).join hv.some).join hu.some).join hout.some)
    (by linarith [ruler T hr])

theorem pass_cap (h : crosses (hills N) a d) : a ≤ 400 := by
  obtain ⟨T⟩ := h
  obtain ⟨u,_,hu⟩ := intermediate_value_Icc T.nonneg
    (Y_cont.comp T.lipschitz.continuous).continuousOn
    (show (0:ℝ) ∈ Icc ((Y ∘ T.go) 0) ((Y ∘ T.go) d) by
      simp only [Function.comp_apply,T.start,T.stop,Y_left,Y_right];norm_num)
  exact (T.inside u).2.trans (on_bar _ hu)

theorem imitation (hN : N 32 = 1) (he : Agree 2049 N M) (hc : Continuous (hills M))
    (h : crosses (hills N) a d) : crosses (hills M) a d := by
  have hd := sub_nonneg.mpr (pass_cap h)
  rw [← sub_sub_cancel 400 a] at h ⊢
  rcases lt_or_ge (400-a) slackY with h'|h'
  · exact move_across hN he hc hd h' h.some
  unfold crosses at h ⊢
  rwa [← low_equal he h']

/-- Identical answers at every floor and every distance budget. No empty-set
    convention for a shortest distance enters the assertion. -/
theorem same_lengths (hN : Slow (frequency N)) (hM : Slow (frequency M))
    (hs : N 32 = 1) (he : Agree 2049 N M) (a d : ℝ) :
    crosses (hills N) a d ↔ crosses (hills M) a d :=
  ⟨imitation hs he (valid_land (works_sway hM)).smooth.continuous,
   imitation ((he 32 (by norm_num)).symm.trans hs) he.symm
    (valid_land (works_sway hN)).smooth.continuous⟩

end Descent
end Detours
