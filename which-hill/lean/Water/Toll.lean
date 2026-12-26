import Water.Stair

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.RootRidge
open Paired Paired.Sard

open Last
open Echo

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}

open Thread (tiny_in no_harmonic finiteAt move_finite)

def eastRow (n : ℕ) := atTurn (π/2) n
def midRow (n : ℕ) := atTurn π n
def westRow (n : ℕ) := atTurn (π/2+π) n
def shallow := Ioc (0:ℝ) (1/128)

theorem rows_order (n : ℕ) : eastRow (n+1) ≤ westRow n ∧
    westRow n ≤ midRow n ∧ midRow n ≤ eastRow n := by
  refine ⟨earlier_turn (by positivity) ?_,earlier_turn (by positivity) ?_,
    earlier_turn (by positivity) ?_⟩
  all_goals push_cast;linarith [Real.pi_pos]

theorem read_turn {n : ℕ} (hu : u ≤ 98) (ht : 0 ≤ t) (hy : atTurn t n ∈ shallow) :
    centre u (atTurn t n) = (1+bonus u*√(atTurn t n))*sin t/16 := by
  rw [swing_near _ hy.2,reads ht hy.1,gain_one hu,one_mul,sin_add_nat_mul_two_pi]

theorem necessary_side (hy : y ∈ shallow) (h : 400 ≤ bank u (x,y)) :
    |x-centre u y| < 1/16 := by
  rw [← row]
  exact trap ⟨hy.1,by linarith [hy.2]⟩ h

theorem east_charge {n : ℕ} (hu : u ≤ 98) (hy : eastRow n ∈ shallow)
    (h : 400 ≤ bank u (a,eastRow n)) : bonus u*√(eastRow n)/16 < a := by
  have he := necessary_side hy h
  unfold eastRow at *
  rw [read_turn hu (by positivity) hy,sin_pi_div_two,mul_one,abs_lt] at he
  linarith

theorem west_charge {n : ℕ} (hu : u ≤ 98) (hy : westRow n ∈ shallow)
    (h : 400 ≤ bank u (b,westRow n)) : b < 0 := by
  have he := necessary_side hy h
  have hn := mul_nonneg (bonus_bound u).1 (sqrt_nonneg (westRow n))
  unfold westRow at *
  rw [read_turn hu (by positivity) hy,sin_add_pi,sin_pi_div_two,abs_lt] at he
  linarith

/-- It suffices to lower-bound the charge on each full turn.
The positive number c is independent of the turn. -/
theorem unbounded {V : ℝ → ℝ} (hm : MonotoneOn V times)
    (hc : 0 < c) (h : ∀ n, eastRow n ∈ shallow → midRow n ∈ shallow →
      westRow n ∈ shallow → c/(↑(n+1:ℕ):ℝ) ≤ V (eastRow n) - V (westRow n)) :
    False := by
  obtain ⟨N,hN⟩ := late (show (0:ℝ) < 1/128 by norm_num)
  have hr (n : ℕ) : eastRow (n+N) ∈ shallow := hN _ (Nat.le_add_left _ _) _ (by positivity)
  have hl (n : ℕ) : westRow (n+N) ∈ shallow := hN _ (Nat.le_add_left _ _) _ (by positivity)
  have hk (n : ℕ) : midRow (n+N) ∈ shallow := hN _ (Nat.le_add_left _ _) _ (by positivity)
  refine no_harmonic (V := fun n => V (eastRow (n+N))) (m := V (-1)) (N+1) hc
    (fun n => hm (by norm_num [times]) (tiny_in (hr n)) (tiny_in (hr n)).1) ?_
  intro n
  have ho : eastRow (n+1+N) ≤ westRow (n+N) := by
    rw [show n+1+N = n+N+1 by omega]
    exact (rows_order _).1
  rw [← Nat.add_assoc]
  exact (h _ (hr n) (hk n) (hl n)).trans
    (sub_le_sub_left (hm (tiny_in (hr (n+1))) (tiny_in (hl n)) ho) _)

theorem price (n : ℕ) :
    (1/(32*π))/(↑(n+1:ℕ):ℝ) ≤ √(eastRow n)/16 := by
  rw [eastRow,atTurn,sqrt_sq (by positivity)]
  push_cast
  field_simp
  linarith [Real.pi_pos]

theorem no_short (hu : u < 98) : ¬ finiteAt (terrain u) 400 := by
  intro h
  obtain ⟨X,V,hs,hd⟩ := Thread.earlier (move_finite across (move_finite wrap h))
  have hm : MonotoneOn V times := fun _ ha _ hb h =>
    sub_nonneg.mp ((abs_nonneg _).trans (hd _ ha _ hb h))
  have hb := bonus_on hu
  refine unbounded hm (show 0 < bonus u*(1/(32*π)) by positivity) ?_
  intro n hr _ hl
  have he := east_charge hu.le hr (hs _ (tiny_in hr))
  have hw := west_charge hu.le hl (hs _ (tiny_in hl))
  have ho := (rows_order n).2
  have hv := hd _ (tiny_in hl) _ (tiny_in hr) (ho.1.trans ho.2)
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (price n) hb.le).trans
    (by linarith [le_abs_self (X (eastRow n)-X (westRow n))])

end Water.RootRidge
