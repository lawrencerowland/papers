import Detours.BankMeter

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Price


open Descent

variable {f : Plane → ℝ} {d b : ℝ}

def best (f : Plane → ℝ) (l d b : ℝ) :=
  fits f d b ∧ ∀ d' b', fits f d' b' → d + l*b ≤ d' + l*b'

theorem nonneg (h : fits f d b) : 0 ≤ d ∧ 0 ≤ b := by
  obtain ⟨T,w,hb,hw⟩ := fits_iff.mp h
  exact ⟨T.nonneg,(sub_nonneg.mpr (hw _ _ le_rfl T.nonneg le_rfl).1).trans hb⟩

theorem minimum (hf : Admissible f) (h : fits f d b) : 800-bestPass f ≤ b := by
  have ha := Readings.on_foot (floor_of_budget hf (fits_iff.mp h))
  have hb : 800-b ≤ bestPass f := le_csSup (floors_bdd f) ha
  linarith

/- The descent budget is now a variable. Bound it by B, then store the
   account in one compact space and impose the smaller cap at each time. -/
theorem closed (hf : Continuous f) (B : ℝ) :
    IsClosed {p : ℝ × ℝ | fits f p.1 p.2 ∧ p.2 ≤ B} := by
  haveI : CompactSpace frame := isCompact_iff_compactSpace.mp frame_compact
  let A := (ℝ × ℝ) × ((ℝ → frame) × (ℝ → Icc (0:ℝ) B))
  let K : Set A := {p | p.1.2 ≤ B ∧ consistent (B := B) f (p.1.1,p.2) ∧
                   ∀ s : ℝ, (p.2.2 s).val ≤ p.1.2}
  have hc : IsClosed K := by
    simp only [K,setOf_and,setOf_forall]
    refine (isClosed_le continuous_fst.snd continuous_const).inter
      (((consistent_closed (B := B) hf).preimage (continuous_fst.fst.prodMk continuous_snd)).inter
        (isClosed_iInter fun s => isClosed_le ?_ continuous_fst.snd))
    exact continuous_subtype_val.comp ((continuous_apply s).comp continuous_snd.snd)
  have eq : {p : ℝ × ℝ | fits f p.1 p.2 ∧ p.2 ≤ B} = Prod.fst '' K := by
    ext ⟨d,b⟩
    constructor
    · rintro ⟨h,hb⟩
      change fits f d b at h
      have hw : d ∈ {x | Can f P Q x b} := fits_iff.mp h
      rw [records] at hw
      obtain ⟨⟨d',T,c⟩,hw,he⟩ := hw
      change d' = d at he
      subst d'
      let w := fun s => (⟨(c s).val,(c s).property.1,(c s).property.2.trans hb⟩ : Icc (0:ℝ) B)
      refine ⟨((d,b),T,w),⟨hb,?_,fun s => (c s).property.2⟩,rfl⟩
      exact ⟨hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1,fun s t => hw.2.2.2.2 s t⟩
    rintro ⟨⟨⟨r,a⟩,T,c⟩,⟨ha,hw,hb⟩,he⟩
    change (r,a) = (d,b) at he
    cases he
    let w := fun s => (⟨(c s).val,(c s).property.1,hb s⟩ : Icc (0:ℝ) b)
    refine ⟨fits_iff.mpr ?_,ha⟩
    change d ∈ {x | Can f P Q x b}
    rw [records]
    refine ⟨(d,T,w),?_,rfl⟩
    exact ⟨hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1,fun s t => hw.2.2.2.2 s t⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace K hc

end Price
end Detours
