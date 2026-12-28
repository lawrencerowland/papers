import Grooves.Cycles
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

def phase (i : ℕ) (p : Plane) :=
  (rho p-G.edgeR i (direction p).1) /
    (G.edgeR (i+1) (direction p).1-G.edgeR i (direction p).1)

def InCell (i : ℕ) (p : Plane) := G.phase i p ∈ Icc (0:ℝ) 1

theorem phase_smooth (i : ℕ) (hp : 0 < rho p) : ContDiffAt ℝ ∞ (G.phase i) p := by
  have h := dir_smoothAt hp
  have h' := rho_smoothAt hp
  have he (k : ℕ) : ContDiffAt ℝ ∞ (fun y => G.edgeR k (direction y).1) p :=
    (G.edge_smooth k).contDiffAt.comp p h.fst
  exact (h'.sub (he i)).div ((he (i+1)).sub (he i)) (G.gap_pos _ _).ne'

theorem phase_nonpos (i : ℕ) (p : Plane) :
    G.phase i p ≤ 0 ↔ rho p ≤ G.edgeR i (direction p).1 := by
  rw [phase,div_le_iff₀ (G.gap_pos _ _),zero_mul,sub_nonpos]

theorem phase_ge (i : ℕ) (p : Plane) :
    1 ≤ G.phase i p ↔ G.edgeR (i+1) (direction p).1 ≤ rho p := by
  rw [phase,le_div_iff₀ (G.gap_pos _ _),one_mul,sub_le_sub_iff_right]

theorem cell_iff (i : ℕ) (p : Plane) :
    G.InCell i p ↔ G.edgeR i (direction p).1 ≤ rho p ∧
      rho p ≤ G.edgeR (i+1) (direction p).1 := by
  rw [InCell,mem_Icc,phase,le_div_iff₀ (G.gap_pos _ _),div_le_iff₀ (G.gap_pos _ _),
    zero_mul,one_mul,sub_nonneg,sub_le_sub_iff_right]

theorem cell_annulus (hi : i < G.n) (hc : G.InCell i p) :
    s.a ≤ rho p ∧ rho p ≤ s.R := by
  obtain ⟨h₁,h₂⟩ := (G.cell_iff i p).mp hc
  exact ⟨(G.edge_min i _).trans h₁,h₂.trans
    (((G.edge_incr _).monotone (show i+1 ≤ G.n from hi)).trans_eq (G.edge_end _))⟩

theorem cell_pos (hc : G.InCell i p) : 0 < rho p :=
  s.ap.trans_le ((G.edge_min i _).trans ((G.cell_iff i p).mp hc).1)

theorem annulus_cell (hp : s.a ≤ rho p) (hp' : rho p ≤ s.R) :
    ∃ i < G.n, G.InCell i p := by
  suffices ∀ n : ℕ, 0 < n → rho p ≤ G.edgeR n (direction p).1 →
      ∃ i < n, G.InCell i p by
    exact this _ G.np (hp'.trans_eq (G.edge_end _).symm)
  intro n
  induction n with
  | zero => intro hn;exact (lt_irrefl _ hn).elim
  | succ n ih =>
    intro _ h
    rcases le_or_gt (G.edgeR n (direction p).1) (rho p) with hl|hl
    · exact ⟨n,by omega,(G.cell_iff _ _).mpr ⟨hl,h⟩⟩
    have hn : 0 < n := by
      by_contra! h₀
      rw [show n = 0 by omega,G.edge_zero] at hl
      exact hl.not_ge hp
    obtain ⟨i,hi,hc⟩ := ih hn hl.le
    exact ⟨i,by omega,hc⟩

theorem earlier (hc : G.InCell i p) (hj : j < i) : 1 ≤ G.phase j p :=
  (G.phase_ge j p).mpr (((G.edge_incr _).monotone (show j+1 ≤ i from hj)).trans
    ((G.cell_iff _ _).mp hc).1)

theorem later (hc : G.InCell i p) (hj : i < j) : G.phase j p ≤ 0 :=
  (G.phase_nonpos j p).mpr (((G.cell_iff _ _).mp hc).2.trans
    ((G.edge_incr _).monotone (show i+1 ≤ j from hj)))

theorem phase_inner (i : ℕ) (hp : rho p ≤ s.a) : G.phase i p ≤ 0 :=
  (G.phase_nonpos _ _).mpr (hp.trans (G.edge_min _ _))

theorem phase_outer (hi : i < G.n) (hp : s.R ≤ rho p) : 1 ≤ G.phase i p :=
  (G.phase_ge _ _).mpr (((G.edge_incr _).monotone (show i+1 ≤ G.n from hi)).trans
    ((G.edge_end _).trans_le hp))

theorem phase_reflect (i : ℕ) (p : Plane) :
    G.phase i (reflect p) = G.phase i p := by
  rw [phase,phase,dir_reflect,rho_reflect];rfl

end Grid

end Sharp
end Grooves
