import MountainPasses.Ridge.Saddle.BalanceLaw

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal
namespace MountainPasses.Ridge.Sector

variable {v t h : ℝ} {f : ℝ → ℝ}

theorem split_measure (μ : Measure ℝ) {a : ℝ} (hz : μ {0} = 0) (D : Set ℝ) (hD : MeasurableSet D) :
    μ (D ∩ Icc (-a) a) = μ (D ∩ Ico (-a) 0) + μ (D ∩ Ioc 0 a) := by
  have he : (D ∩ Icc (-a) a) \ {0} =
      (D ∩ Ico (-a) 0) ∪ (D ∩ Ioc 0 a) := by
    ext x
    simp only [mem_inter_iff,mem_union,mem_diff,mem_singleton_iff,mem_Icc,mem_Ico,mem_Ioc]
    constructor
    · rintro ⟨⟨hd,hl,hu⟩,hn⟩
      rcases lt_or_gt_of_ne hn with h|h
      · exact Or.inl ⟨hd,hl,h⟩
      exact Or.inr ⟨hd,h,hu⟩
    rintro (⟨hd,hl,hu⟩|⟨hd,hl,hu⟩)
    · exact ⟨⟨hd,hl,by linarith⟩,hu.ne⟩
    exact ⟨⟨hd,by linarith,hu⟩,hl.ne'⟩
  rw [← measure_diff_null hz,he]
  exact measure_union (by
    exact disjoint_left.mpr fun _ h1 h2 => h1.2.2.not_gt h2.2.1) (hD.inter measurableSet_Ioc)

theorem constant_law {μ : Measure ℝ} [IsFiniteMeasure μ] {a c : ℝ}
    (hc : 0 < c) (hz : μ {0} = 0)
    (hp : ∀ x ∈ Ioc (0:ℝ) a, μ (Ioc 0 x) = ENNReal.ofReal (c*x))
    (hn : ∀ x ∈ Ioc (0:ℝ) a, μ (Ico (-x) 0) = ENNReal.ofReal (c*x)) :
    μ.restrict (Icc (-a) a) = ENNReal.ofReal c • volume.restrict (Icc (-a) a) := by
  let ν : Measure ℝ := ENNReal.ofReal c • volume
  have pos : μ.restrict (Ioc 0 a) = ν.restrict (Ioc 0 a) := by
    apply Measure.ext_of_Iic
    intro x
    have he : Iic x ∩ Ioc 0 a = Ioc 0 (min a x) := by
      ext t
      simp only [mem_inter_iff,mem_Iic,mem_Ioc,le_min_iff]
      tauto
    rw [Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,he]
    rcases le_or_gt (min a x) 0 with h|h
    · rw [Ioc_eq_empty_of_le h,measure_empty,measure_empty]
    rw [hp _ ⟨h,min_le_left _ _⟩,ENNReal.ofReal_mul hc.le]
    simp only [ν,Measure.smul_apply,smul_eq_mul,Real.volume_Ioc,sub_zero]
  have neg : μ.restrict (Ico (-a) 0) = ν.restrict (Ico (-a) 0) := by
    apply Measure.ext_of_Ici
    intro x
    have he : Ici x ∩ Ico (-a) 0 = Ico (-(min a (-x))) 0 := by
      ext t
      have hn : -(min a (-x)) = max (-a) x := by
        rcases le_total a (-x) with ht|ht
        · rw [min_eq_left ht,max_eq_left (by linarith)]
        rw [min_eq_right ht,max_eq_right (by linarith),neg_neg]
      simp only [mem_inter_iff,mem_Ici,mem_Ico,hn,max_le_iff]
      tauto
    rw [Measure.restrict_apply measurableSet_Ici,Measure.restrict_apply measurableSet_Ici,he]
    rcases le_or_gt (min a (-x)) 0 with h|h
    · rw [Ico_eq_empty_of_le (by linarith : 0 ≤ -(min a (-x))),measure_empty,measure_empty]
    rw [hn _ ⟨h,min_le_left _ _⟩,ENNReal.ofReal_mul hc.le]
    simp only [ν,Measure.smul_apply,smul_eq_mul,Real.volume_Ico,zero_sub,neg_neg]
  rw [← Measure.restrict_smul]
  change _ = ν.restrict _
  have hv : ν {0} = 0 := by simp [ν]
  ext D hD
  rw [Measure.restrict_apply hD,Measure.restrict_apply hD,split_measure μ hz D hD,
    split_measure ν hv D hD]
  rw [← Measure.restrict_apply hD,← Measure.restrict_apply hD,neg,pos]
  rw [Measure.restrict_apply hD, Measure.restrict_apply hD]

variable (g : FiniteScale f)
include g

/-- One height interval works for all discs with a fixed positive lower radius. -/
theorem saddle_density {r : ℝ} (hr : 0 < r) :
    ∃ a > 0, ∀ R ≥ r, (localLaw f R).restrict (Icc (-a) a) =
      ENNReal.ofReal (coeff f R) • volume.restrict (Icc (-a) a) := by
  let a := min (min (f r) 1) (r^2/(2*B f 1))
  have hp := g.B_gauge.pos one_pos
  have ha : 0 < a :=
    lt_min (lt_min (g.pos hr) one_pos) (div_pos (sq_pos_of_pos hr) (by positivity))
  refine ⟨a,ha,fun R hmin => ?_⟩
  have hR := hr.trans_le hmin
  have hs : r^2 ≤ R^2 := by gcongr
  have hb {h} (hh : h ∈ Ioc 0 a) : h ≤ f R ∧ 5/4*B f h ≤ R^2 := by
    obtain ⟨hh,hx⟩ := hh
    obtain ⟨ht,hu⟩ := le_min_iff.mp hx
    obtain ⟨hf,h1⟩ := le_min_iff.mp ht
    refine ⟨hf.trans (g.strict.monotoneOn hr hR hmin),le_trans ?_ hs⟩
    have hu' := (le_div_iff₀ (by positivity : 0 < 2*B f 1)).mp hu
    linarith [g.B_gauge.chord hh h1, g.B_gauge.pos hh]
  haveI : IsFiniteMeasure (volume.restrict (closedBall (0:ℂ) R)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  haveI : IsFiniteMeasure (localLaw f R) := Measure.isFiniteMeasure_map _ _
  exact constant_law (coeff_pos g hR) (local_zero g hR)
    (fun _ hh => local_pos g hh.1 hR (hb hh).1 (hb hh).2)
    (fun _ hh => local_neg g hh.1 hR (hb hh).1 (hb hh).2)

end MountainPasses.Ridge.Sector
