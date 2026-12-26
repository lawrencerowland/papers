import Water.Search

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Compass
open Paired Paired.Sard

open Last SixCases LocalView Movie

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


/-! Even the promise of a changed frame gives no finite common
budget. All six possibilities survive the same initial transcript. -/
open Echo

theorem another (C F D J : Prop) (h : possible C F D J) :
    ∃ u ∈ Icc (97:ℝ) 100, u ≠ 99 ∧ answers (landscape u) C F D J := by
  obtain ⟨u,hu,ha⟩ := (exhaustive _ _ _ _).mp h
  by_cases he : u = 99
  · subst u
    have hc := ha.1.mp ((continuous_case _).mpr (by norm_num))
    have hf := ha.2.1.mp ((finite_case _).mpr (by norm_num))
    have hd := ha.2.2.1.mp ((budget_case _).mpr endpoint.1.1.le)
    have hj := ha.2.2.2.mp ((together_case _).mpr ⟨by norm_num,endpoint.1.1.le⟩)
    refine ⟨98.5,by norm_num,by norm_num,?_⟩
    have hl : (197:ℝ)/2 ≤ cutoff := by linarith [endpoint.1.1]
    norm_num [answers,continuous_case,finite_case,budget_case,together_case,hc,hf,hd,hj,hl,mem_Ioc]
  exact ⟨u,hu,he,ha⟩

theorem changed_frames (hd : 0 < d) (C F D J : Prop) (h : possible C F D J) :
    ∃ t ∈ Ioo (0:ℝ) d, film t ≠ reference ∧ answers (film t) C F D J := by
  obtain ⟨u,hu,he,ha⟩ := another C F D J h
  obtain ⟨t,ht,hh⟩ := all_settings hu hd
  have ht' : index t = u := by rw [index,if_pos ht.1,hh]
  refine ⟨t,ht,?_,?_⟩
  · rw [Ne,reference_iff,ht'];exact he
  rw [classification,ht'];exact ha

theorem no_budget {State Out : Type} (M : Instrument State Out) (s : State)
    (n k : ℕ) (hd : 0 < d) :
    ∀ C F D J : Prop, possible C F D J ↔
      ∃ t ∈ Ioo (0:ℝ) d, film t ≠ reference ∧ faithful (film t) ∧
        near k d (film t) reference ∧ run M (film t) n s = run M reference n s ∧
        answers (film t) C F D J := by
  obtain ⟨A,hA⟩ := tested M n s
  obtain ⟨b,hb,hs⟩ := whole_film.2.2.2 A k d hd
  rw [initial] at hs
  intro C F D J
  refine ⟨fun h => ?_,fun ⟨t,_,_,_,_,_,ha⟩ => necessary (only_time t).1 ha⟩
  obtain ⟨t,ht,he,ha⟩ := changed_frames hb.1 C F D J h
  exact ⟨t,⟨ht.1,ht.2.trans hb.2⟩,he,only_time t,(hs _ ht).1,hA _ (hs _ ht).2,ha⟩

end Water.Compass
