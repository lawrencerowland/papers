import DelayedDigit
/-! Five bits per position. The lamp reads the ordinary cylinder 11. The fourth bit at suitable later positions gives the colour. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]
variable {α β : Reel}

def flag (i : ℕ) (x : Frame) (d : Digit) : Bool :=
  if i < 2 then decide (clear x) else if i = 3 then decide (d = 1) else false

def stream (x : Reel) : Word := fun i => flag (i%5) (x (i/5)) (ink x (i/5))

theorem read_bit (x : Reel) (t : ℕ) (b : i < 5) :
    stream x (5*t+i) = flag i (x t) (ink x t) := by
  unfold stream
  rw [show (5*t+i)%5=i by omega,show (5*t+i)/5=t by omega]

theorem flag_cont (i : ℕ) : Continuous (fun p : Frame × Digit => flag i p.1 p.2) := by
  let f := fun q : (Bool × Digit × Chips 0) × Digit => flag i (q.1.1,q.1.2.1,0) q.2
  have c : Continuous f := continuous_of_discreteTopology
  exact c.comp (((read_cont 0).comp continuous_fst).prod_mk continuous_snd)

theorem stream_cont : Continuous stream :=
  continuous_pi fun i => (flag_cont (i%5)).comp ((continuous_apply (i/5)).prod_mk (ink_cont (i/5)))

theorem stream_fit (b : fit k α β) (h : i < k) : stream α i = stream β i := by
  have d : i/5 < k := by omega
  have e := b _ d
  have r : (α (i/5)).1 = (β (i/5)).1 := congrArg (fun d : Bool × Digit × Chips k => d.1) e
  have p : (α (i/5)).2.1 = (β (i/5)).2.1 := congrArg (fun d : Bool × Digit × Chips k => d.2.1) e
  have u : clear (α (i/5)) ↔ clear (β (i/5)) := by simp only [clear,r,p]
  simp only [stream,flag,u,ink_fit b d]

theorem stream_shift (x : Reel) (d : p k ∣ t) (q : ¬slot t) (l : i < k) :
    stream x (5*t+i) = stream (advance^[t] x) i := by
  rw [stream,stream,show (5*t+i)%5 = i%5 by omega,show (5*t+i)/5=t+i/5 by omega,shift]
  rw [ink_shift x d q (by have := grows k;omega : i/5 < p k)]

def shinesAt (w : Word) (t : ℕ) :=
  w (t+0) = true ∧ w (t+1) = true

theorem beam (x : Reel) (t : ℕ) : shinesAt (stream x) (5*t) ↔ clear (x t) := by
  simp only [shinesAt,read_bit x t (by decide : 0 < 5),read_bit x t (by decide : 1 < 5)]
  simp [flag]

theorem no_stray (x : Reel) (b : shinesAt (stream x) t) : 5 ∣ t := by
  have no (m : ℕ) (a : m%5 = 2 ∨ m%5 = 4) : stream x m ≠ true := by
    rcases a with h|h <;> simp [stream,flag,h]
  have q (r : ℕ) (e : stream x r = true) : ¬ (r%5 = 2 ∨ r%5 = 4) := fun v => no r v e
  have := q _ b.1
  have h := q _ b.2
  omega
end
end Lens

#print axioms Lens.read_bit
#print axioms Lens.flag_cont
#print axioms Lens.stream_cont
#print axioms Lens.stream_fit
#print axioms Lens.stream_shift
#print axioms Lens.beam
#print axioms Lens.no_stray
