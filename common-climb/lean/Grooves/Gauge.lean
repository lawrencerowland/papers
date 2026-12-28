import Grooves.Depth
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

def pitch := s.R/((G.n:ℝ)+1)
def tick (i : ℕ) := G.pitch*(1+i)
def mark (i : ℕ) (t : ℝ) := G.pitch*(1+i+rise 1 t)
def level (p : Plane) := rise 1 (rho p^2/s.a^2)
def stepUp (i : ℕ) (p : Plane) := rise 1 (G.phase i p)
def gauge (p : Plane) := G.pitch*(level (s:=s) p + ∑ i ∈ Finset.range G.n, G.stepUp i p)

theorem pitch_pos : 0 < G.pitch := div_pos s.Rp (by positivity)

theorem tick_zero : G.tick 0 = G.pitch := by simp [tick]
theorem tick_last : G.tick G.n = s.R := by
  rw [tick,pitch,add_comm (1:ℝ),div_mul_cancel₀ _ (by positivity)]

theorem tick_strict : StrictMono G.tick := by
  intro i j h
  unfold tick
  exact mul_lt_mul_of_pos_left (add_lt_add_left (show (i:ℝ)<j by exact_mod_cast h) _) G.pitch_pos

theorem mark_zero (i : ℕ) : G.mark i 0 = G.tick i := by
  rw [mark,rise_lo zero_lt_one le_rfl,add_zero];rfl

theorem mark_one (i : ℕ) : G.mark i 1 = G.tick (i+1) := by
  rw [mark,rise_hi zero_lt_one le_rfl,tick,Nat.cast_add,Nat.cast_one,add_assoc]

theorem mark_strict (i : ℕ) : StrictMonoOn (G.mark i) (Icc (0:ℝ) 1) := by
  intro x hx y hy h
  exact mul_lt_mul_of_pos_left (add_lt_add_left
    (rise_strict zero_lt_one le_rfl hx hy h) _) G.pitch_pos

theorem mark_bounds (i : ℕ) (t : ℝ) :
    G.tick i ≤ G.mark i t ∧ G.mark i t ≤ G.tick (i+1) := by
  unfold mark tick
  rw [Nat.cast_add,Nat.cast_one,← add_assoc]
  obtain ⟨ha,hb⟩ := rise_bounds zero_lt_one t
  constructor <;> apply mul_le_mul_of_nonneg_left _ G.pitch_pos.le <;> linarith

@[fun_prop] theorem level_smooth (s : Spec) : ContDiff ℝ ∞ (level (s:=s)) := by
  unfold level
  simp_rw [rho_sq]
  fun_prop

@[fun_prop] theorem stepUp_smooth (i : ℕ) : ContDiff ℝ ∞ (G.stepUp i) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  rcases le_or_gt (rho p) 0 with h|h
  · have he : G.stepUp i =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [rho_cont.continuousAt.eventually (gt_mem_nhds (h.trans_lt s.ap))] with q hq
      exact rise_lo zero_lt_one (G.phase_inner i hq.le)
    exact contDiffAt_const.congr_of_eventuallyEq he
  exact (rise_smooth _).contDiffAt.comp p (G.phase_smooth i h)

@[fun_prop] theorem gauge_smooth : ContDiff ℝ ∞ G.gauge := by
  unfold gauge
  fun_prop

theorem level_one (hp : s.a ≤ rho p) : level (s:=s) p = 1 := by
  apply rise_hi zero_lt_one
  rw [le_div_iff₀ (pow_pos s.ap 2),one_mul]
  exact pow_le_pow_left₀ s.ap.le hp 2

theorem level_zero (s : Spec) : level (s:=s) 0 = 0 :=
  rise_lo zero_lt_one (by simp [rho_origin])

theorem gauge_inner (hp : rho p ≤ s.a) : G.gauge p = G.pitch*level (s:=s) p := by
  rw [gauge,Finset.sum_eq_zero (fun i _ => show G.stepUp i p = 0 from
    rise_lo zero_lt_one (G.phase_inner i hp)),add_zero]

theorem gauge_zero : G.gauge 0 = 0 := by
  rw [G.gauge_inner (rho_origin.trans_le s.ap.le),level_zero,mul_zero]

theorem gauge_outer (hp : s.R ≤ rho p) : G.gauge p = s.R := by
  have hs : (∑ i ∈ Finset.range G.n, G.stepUp i p) = (G.n:ℝ) := by
    calc
      _ = ∑ _i ∈ Finset.range G.n, (1:ℝ) := Finset.sum_congr rfl
        (fun _ hi => rise_hi zero_lt_one (G.phase_outer (Finset.mem_range.mp hi) hp))
      _ = _ := by simp
  rw [gauge,hs,level_one (s.aR.le.trans hp)]
  exact G.tick_last

theorem gauge_reflect (p : Plane) : G.gauge (reflect p) = G.gauge p := by
  simp only [gauge,stepUp,level,G.phase_reflect,rho_reflect]

end Grid

end Sharp
end Grooves
