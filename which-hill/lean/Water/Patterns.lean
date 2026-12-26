import Water.SixCases

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.SixCases
open Paired Paired.Sard

open Last Echo Together
open Thread (finiteAt optimum)

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}

/-! These are exactly the logical possibilities. The implications
hold on every admissible square. A single recorded family witnesses
all the converses required to make the classification complete. -/

def answers (f : Plane → ℝ) (C F D J : Prop) : Prop :=
  (400 ∈ floors f ↔ C) ∧ (finiteAt f 400 ↔ F) ∧
  (feasible f 400 ↔ D) ∧ (both f ↔ J)

def possible (C F D J : Prop) : Prop :=
  (F → C) ∧ (D → C) ∧ (J → F ∧ D)

variable {C F D J : Prop}

theorem necessary {f : Plane → ℝ} (hf : Admissible f) (h : answers f C F D J) :
    possible C F D J := by
  obtain ⟨hc,hr,hd,hj⟩ := h
  refine ⟨fun a => hc.mp ?_,fun b => hc.mp (payable hf (hd.mpr b)),
    fun c => ⟨hr.mp (finite hf (hj.mpr c)),hd.mp (afford (hj.mpr c))⟩⟩
  obtain ⟨X,Y,hw,he,_⟩ := hr.mpr a
  exact ⟨X,Y,hw,he⟩

theorem exhaustive (C F D J : Prop) :
    possible C F D J ↔ ∃ u ∈ Icc (97:ℝ) 100, answers (landscape u) C F D J := by
  refine ⟨fun h => ?_,fun ⟨u,_,ha⟩ => necessary (peaks u).1 ha⟩
  have h₁ : (99:ℝ) ≤ cutoff := endpoint.1.1.le
  have h₄ : ¬ (100:ℝ) ≤ cutoff := by linarith [Calibrate.cutoff_upper]
  have h₅ : (97:ℝ) ≤ cutoff := by linarith
  have h₆ : (98:ℝ) ≤ cutoff := by linarith
  have hv (u : ℝ) : answers (landscape u) C F D J ↔
      (u ≤ 199/2 ↔ C) ∧ (u ∈ Ico (98:ℝ) (199/2) ↔ F) ∧
        (u ≤ cutoff ↔ D) ∧ (u ∈ Ioc (98:ℝ) cutoff ↔ J) := by
    rw [answers,continuous_case,finite_case,budget_case,together_case]
  obtain ⟨hf,hd,hj⟩ := h
  by_cases hJ : J
  · obtain ⟨hF,hD⟩ := hj hJ
    refine ⟨99,by norm_num,(hv _).mpr ?_⟩
    norm_num [mem_Ico,mem_Ioc,hf hF,hF,hD,hJ,h₁]
  by_cases hF : F
  · by_cases hD : D
    · refine ⟨98,by norm_num,(hv _).mpr ?_⟩
      norm_num [mem_Ico,mem_Ioc,hf hF,hF,hD,hJ,h₆]
    refine ⟨99.4,by norm_num,(hv _).mpr ?_⟩
    norm_num [mem_Ico,mem_Ioc,hf hF,hF,hD,hJ]
    linarith [Calibrate.cutoff_upper]
  by_cases hD : D
  · refine ⟨97,by norm_num,(hv _).mpr ?_⟩
    norm_num [mem_Ico,mem_Ioc,hd hD,hF,hD,hJ,h₅]
  by_cases hC : C
  · refine ⟨99.5,by norm_num,(hv _).mpr ?_⟩
    norm_num [mem_Ico,mem_Ioc,hC,hF,hD,hJ]
    exact endpoint.1.2
  refine ⟨100,by norm_num,(hv _).mpr ?_⟩
  norm_num [mem_Ico,mem_Ioc,hC,hF,hD,hJ,h₄]

theorem all_in_one : ∃ H : ℝ → Plane → ℝ,
    ContDiff ℝ ∞ (fun p : ℝ × Plane => H p.1 p.2) ∧
    (∀ u, Admissible (H u) ∧ link (H u) 400 ∧ bestPass (H u) = 400) ∧
    (∀ u v, same (H u) (H v)) ∧
    ∀ C F D J : Prop, possible C F D J ↔
      ∃ u ∈ Icc (97:ℝ) 100, answers (H u) C F D J :=
  ⟨landscape,varies,peaks,observed,exhaustive⟩

end Water.SixCases
