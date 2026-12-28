import Grooves.Grid
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

namespace Grid
variable {s : Spec} (G : Grid s) {i j : ℕ} {r t x y : ℝ} {p q u v : Plane}

theorem exists_grid (s : Spec) : Nonempty (Grid s) := by
  obtain ⟨m,hm,hm',hm''⟩ := s.choose_speed
  obtain ⟨F,hF,hF'⟩ := s.choose_fan hm' hm''
  obtain ⟨K,hK,hctrl⟩ := F.controls s.ap
  obtain ⟨k,hk,d,hd,hs,ha,hc⟩ := s.choose_step F K hF'
  refine ⟨⟨F,K,hK,hctrl,k*F.J,Nat.mul_pos hk F.positive,Nat.mul_mod_left _ _,
    d,hd,?_,m,hm,ha,?_,hc⟩⟩
  · rw [Nat.mul_div_cancel _ F.positive,Nat.cast_mul]
    linarith
  rw [Nat.cast_mul]
  apply le_of_mul_le_mul_right _ (by linarith [F.Jp] : 0 < (F.J:ℝ)+1)
  rw [← hs] at hF
  linarith

def h := G.d*G.m
def rate := lossRate G.m G.A.e G.K G.d
theorem hp : 0 < G.h := mul_pos G.dp G.mp
theorem acc : 2*G.h ≤ s.δ := (le_min_iff.mp G.small).1
theorem tiny : 2*G.h ≤ 1 := (le_min_iff.mp G.small).2
theorem rate_pos : 0 < G.rate := by
  unfold rate lossRate
  have := G.A.ep
  have := G.kn
  have := G.dp
  have := G.mp
  positivity

def index (i : ℕ) := i % G.A.J
def turnNo (i : ℕ) := i / G.A.J
def seqNo (i : ℕ) := (i:ℝ)+(G.turnNo i:ℝ)
def edgeR (i : ℕ) (x : ℝ) :=
  s.a+G.d*(G.seqNo i+G.A.shift (G.index i) x)
def width (i : ℕ) (x : ℝ) := 1+G.A.extra (G.index i) x

theorem finite_index (i : ℕ) : G.index i < G.A.J := Nat.mod_lt _ G.A.positive

theorem count (i : ℕ) : G.index i+G.A.J*G.turnNo i = i :=
  Nat.mod_add_div _ _

theorem rolls (i : ℕ) : (G.index (i+1) = G.index i+1 ∧ G.turnNo (i+1) = G.turnNo i) ∨
    (G.index i+1 = G.A.J ∧ G.index (i+1) = 0 ∧ G.turnNo (i+1) = G.turnNo i+1) := by
  have hp := G.A.positive
  have hl : G.index i+1 ≤ G.A.J := G.finite_index i
  have he : G.index (i+1) = (G.index i+1)%G.A.J := by
    unfold index
    rw [Nat.mod_add_mod]
  rcases lt_or_eq_of_le hl with h|h
  · left
    rw [Nat.mod_eq_of_lt h] at he
    exact ⟨he,Nat.eq_of_mul_eq_mul_left hp (by have := G.count i;have := G.count (i+1);omega)⟩
  rw [h,Nat.mod_self] at he
  refine Or.inr ⟨h,he,Nat.eq_of_mul_eq_mul_left hp ?_⟩
  rw [Nat.mul_succ]
  have := G.count i
  have := G.count (i+1)
  omega

theorem edge_succ (i : ℕ) (x : ℝ) :
    G.edgeR (i+1) x = s.a+G.d*(G.seqNo i+1+G.A.shift (G.index i+1) x) := by
  unfold edgeR seqNo
  rw [Nat.cast_add,Nat.cast_one]
  rcases G.rolls i with ⟨h₁,h₂⟩|⟨h₁,h₂,h₃⟩
  · rw [h₁,h₂];ring
  rw [h₁,h₂,h₃,G.A.shift_zero,G.A.shift_last,Nat.cast_add,Nat.cast_one]
  ring

theorem edge_gap (i : ℕ) (x : ℝ) :
    G.edgeR (i+1) x-G.edgeR i x = G.d*G.width i x := by
  rw [G.edge_succ,edgeR,width,Fan.extra]
  ring

theorem width_min (i : ℕ) (x : ℝ) : 1 ≤ G.width i x :=
  le_add_of_nonneg_right (G.A.extra_bounds (G.finite_index i) x).1

theorem width_pos (i : ℕ) (x : ℝ) : 0 < G.width i x :=
  zero_lt_one.trans_le (G.width_min i x)

theorem gap_pos (i : ℕ) (x : ℝ) : 0 < G.edgeR (i+1) x-G.edgeR i x :=
  (G.edge_gap i x).symm ▸ mul_pos G.dp (G.width_pos i x)

theorem edge_incr (x : ℝ) : StrictMono (fun i => G.edgeR i x) :=
  strictMono_nat_of_lt_succ (fun i => sub_pos.mp (G.gap_pos i x))

theorem edge_zero (x : ℝ) : G.edgeR 0 x = s.a := by
  simp [edgeR,seqNo,index,turnNo,Fan.shift_zero]

theorem edge_end (x : ℝ) : G.edgeR G.n x = s.R := by
  rw [edgeR,index,G.cycle,G.A.shift_zero,add_zero]
  exact G.span

theorem edge_min (i : ℕ) (x : ℝ) : s.a ≤ G.edgeR i x :=
  (G.edge_zero x).symm.trans_le ((G.edge_incr x).monotone (Nat.zero_le i))

@[fun_prop] theorem edge_smooth (i : ℕ) : ContDiff ℝ ∞ (G.edgeR i) := by
  unfold edgeR
  fun_prop

end Grid

end Sharp
end Grooves
