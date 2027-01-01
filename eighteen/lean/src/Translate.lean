import Past

/-! Cylinder equalities determine the measures on the past and
then on the whole space. We use genuine shift invariance. -/
namespace Eighteen
open Classical
noncomputable section
namespace Line
open Set Filter MeasureTheory
open MeasurableSpace
variable {p : Mass} {w v : Word} {n m : ℕ} {x : World} {a b : Toss} {i j : ℤ}
variable {μ ν : Measure World} {E : Set World}

theorem on_past (μ ν : Measure World) [IsFiniteMeasure μ]
    (e : ∀ w, μ (cyl i w) = ν (cyl i w)) (k : MeasurableSet[past i] E) :
    μ E = ν E := by
  have t : μ.trim (past_le i) = ν.trim (past_le i) := by
    apply Measure.ext_of_generateFrom_of_iUnion (range (cyl i)) (fun _ => univ)
      rfl (prefix_pi i) (by ext; simp) (fun _ => ⟨[],nil_cell i⟩)
    · intro _
      rw [trim_measurableSet_eq _ MeasurableSet.univ]
      exact measure_ne_top _ _
    · rintro _ ⟨w,rfl⟩
      rw [trim_measurableSet_eq _ (in_past _ _),trim_measurableSet_eq _ (in_past _ _),e]
  rw [← trim_measurableSet_eq (past_le _) k,t,trim_measurableSet_eq _ k]

theorem equal_measures (μ ν : Measure World) [IsFiniteMeasure μ]
    (e : ∀ i w, μ (cyl i w) = ν (cyl i w)) : μ = ν := by
  apply Measure.ext_of_generateFrom_of_iUnion boundedAbove (fun _ => univ)
    full bounded_pi (by ext; simp) (fun _ => ⟨0,MeasurableSet.univ⟩) (fun _ => measure_ne_top _ _)
  rintro E ⟨i,k⟩
  exact on_past _ _ (e i) k

def shift (t : ℤ) (x : World) : World := fun i => x (i + t)

theorem shift_meas (t : ℤ) : Measurable (shift t) :=
  (continuous_pi fun i => continuous_apply (i+t)).measurable

theorem shifted (t i : ℤ) (w : Word) : (shift t) ⁻¹' cyl i w = cyl (i+t) w := by
  induction w generalizing i with
  | nil => simp [nil_cell]
  | cons a w ih =>
    ext x
    rw [mem_preimage,cell_new,cell_new,← mem_preimage (f := shift t),ih]
    rw [show i-1+t = i+t-1 by omega]
    rfl

def Rep (μ : Measure World) (p : Mass) :=
  ∀ i w, μ (cyl i w) = ENNReal.ofReal (p w)

def Stationary (μ : Measure World) := ∀ t : ℤ, μ.map (shift t) = μ

theorem invariant [IsProbabilityMeasure μ] (h : Rep μ p) : Stationary μ := by
  intro t
  apply equal_measures
  intro i w
  rw [Measure.map_apply (shift_meas t) (past_le _ _ (in_past _ _)),shifted,h,h]

def masses (μ : Measure World) : Mass := fun w => (μ (cyl 0 w)).toReal

theorem represents [IsProbabilityMeasure μ] (h : Stationary μ) : Rep μ (masses μ) := by
  intro i w
  rw [masses, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have u := congrArg (fun ν : Measure World => ν (cyl 0 w)) (h i)
  simpa only [Measure.map_apply (shift_meas i) (past_le _ _ (in_past _ _)),
    shifted,zero_add] using u

end Line
end
end Eighteen
