import Detours.Lift

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Jump

/-- Successive pairs of heights, from below and cofinal at 400. -/
structure Levels (x : ℕ → ℝ) : Prop where
  rise : StrictMono x
  low : ∀ n, x n < 400
  top : Tendsto x atTop (𝓝 400)

variable {x : ℕ → ℝ}

theorem Levels.covers (h : Levels x) {t : ℝ} (hl : x 0 ≤ t) (ht : t < 400) :
    ∃ n, t ∈ Ico (x n) (x (n+1)) := by
  have he : ∃ n, t < x n := (h.top.eventually (lt_mem_nhds ht)).exists
  have hn : Nat.find he ≠ 0 := by
    intro h₀
    have := Nat.find_spec he
    rw [h₀] at this
    exact hl.not_gt this
  obtain ⟨n,hn'⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hb := Nat.find_spec he
  rw [hn'] at hb
  exact ⟨n,le_of_not_gt (fun h => by
    have := Nat.find_min' he h
    omega),hb⟩

theorem forms (a₀ : ℝ) (ha₀ : a₀ < 400) (B : ℕ → ℝ → ℝ → Prop)
    (hB : ∀ n (z : ℝ), z < 400 → ∃ a b, z < a ∧ a < b ∧ b < 400 ∧ B n a b) :
    ∃ x, x 0 = a₀ ∧ Levels x ∧ ∀ n, B n (x (2*n+1)) (x (2*n+2)) := by
  let U := {p : ℝ × ℝ // p.2 < 400}
  have h (n : ℕ) (p : U) : ∃ q : U, p.val.2 < q.val.1 ∧
      400-1/((n:ℝ)+1) < q.val.1 ∧ q.val.1 < q.val.2 ∧ B n q.val.1 q.val.2 := by
    obtain ⟨a,b,ha,hb,ht,he⟩ := hB n (max p.val.2 (400-1/((n:ℝ)+1)))
      (max_lt p.property (sub_lt_self _ (by positivity)))
    exact ⟨⟨(a,b),ht⟩,(max_lt_iff.mp ha).1,(max_lt_iff.mp ha).2,hb,he⟩
  choose step hs using h
  let p : ℕ → U := Nat.rec (⟨(a₀,a₀),ha₀⟩ : U) step
  let x (n : ℕ) : ℝ := if n%2=0 then (p (n/2)).val.2 else (p (n/2+1)).val.1
  have h₀ (n : ℕ) : x (2*n) = (p n).val.2 := by
    unfold x;rw [if_pos (by omega),show 2*n/2=n by omega]
  have h₁ (n : ℕ) : x (2*n+1) = (p (n+1)).val.1 := by
    unfold x;rw [if_neg (by omega),show (2*n+1)/2=n by omega]
  have h₂ (n : ℕ) : x (2*n+2) = (p (n+1)).val.2 := by
    rw [show 2*n+2=2*(n+1) by omega,h₀]
  have hm : StrictMono x := by
    apply strictMono_nat_of_lt_succ
    intro m
    obtain ⟨n,rfl|rfl⟩ : ∃ n, m=2*n ∨ m=2*n+1 := ⟨m/2,by omega⟩
    · rw [h₀,h₁];exact (hs n (p n)).1
    rw [h₁,h₂];exact (hs n (p n)).2.2.1
  have hl (n : ℕ) : x n < 400 := by
    apply lt_of_le_of_lt (hm.monotone (show n ≤ 2*n by omega))
    rw [h₀];exact (p n).property
  refine ⟨x,h₀ 0,⟨hm,hl,tendsto_order.2 ⟨?_,?_⟩⟩,?_⟩
  · intro a ha
    obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds (sub_pos.mpr ha))).exists
    have hx : a < x (2*n+1) := by
      rw [h₁]
      apply lt_trans _ (show 400-1/((n:ℝ)+1) < (p (n+1)).val.1 from (hs n (p n)).2.1)
      linarith [show 1/((n:ℝ)+1)<400-a from hn]
    exact (eventually_ge_atTop _).mono fun i hi => hx.trans_le (hm.monotone hi)
  · exact fun a ha => Eventually.of_forall fun n => (hl n).trans ha
  intro n
  rw [h₁,h₂]
  exact (hs n (p n)).2.2.2

end Jump
end Detours
