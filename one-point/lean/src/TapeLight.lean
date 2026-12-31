import TapeShift
import Forest
/-! The lamp is determined by the first two bits. One fixed sequence of later bits gives the display. At aligned times it agrees exactly to the promised precision. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]
variable {α β : Reel}

def torch := {y : Tape | shinesAt y.val 0}
def screen (y : Tape) : Hue := fun i => printBit (y.val (5*p i+3))

theorem torch_clopen : IsClopen torch := by
  have c (i : ℕ) : Continuous (fun y : Tape => y.val i) :=
    (continuous_apply _).comp continuous_subtype_val
  let U := {p : Bool × Bool | p.1 = true ∧ p.2 = true}
  have v := (c 0).prod_mk (c 1)
  exact ⟨(isClosed_discrete U).preimage v,(isOpen_discrete U).preimage v⟩

theorem screen_cont : Continuous screen :=
  continuous_pi fun i => (show Continuous printBit from continuous_of_discreteTopology).comp
    ((continuous_apply (5*p i+3)).comp continuous_subtype_val)

theorem starts_marked (x : Tape) (t : ℕ) :
    nextBit^[t] x ∈ torch ↔ shinesAt x.val t := by
  simp only [torch,mem_setOf,shinesAt,nextBit,Orbit.evaluate,zero_add]

theorem lit_now {x : Tape} (h : x.val = stream α) (t : ℕ) :
    nextBit^[5*t] x ∈ torch ↔ clear (α t) := by
  rw [starts_marked,h,beam]

theorem no_extra {x : Tape} (h : x.val = stream α) (w : nextBit^[t] x ∈ torch) : 5 ∣ t :=
  no_stray α (by rw [←h];exact (starts_marked _ _).mp w)

theorem read_colour {x : Tape} (h : x.val = stream α) (u : p (k+1) ∣ t) :
    screen (nextBit^[5*t] x) k = (α t).2.2 k := by
  rw [screen,nextBit,Orbit.evaluate,h,show 5*t+(5*p k+3) = 5*(t+p k)+3 by omega,
    read_bit _ _ (by decide : 3 < 5),recorded_digit α u]
  simp only [flag,show ¬(3:ℕ)<2 by omega,if_neg,if_pos]
  exact congrFun (spells (α t).2.2) k

theorem grid_colour (A : Bank) (u : p n ∣ t) :
    take n (screen (nextBit^[5*t] (beginTape A))) = take n (reel (dark A) t).2.2 := by
  funext i
  exact read_colour (x:=beginTape A) (α:=reel (dark A)) rfl
    (dvd_trans (divides (show i.val+1 ≤ n from i.isLt)) u)

theorem own_screen (A : Bank) (s : Word) (z g : Hue) : screen (litTape A s z g) = g := by
  have e : screen (litTape A s z g) = display (friend A s z g) := by
    funext i
    exact read_colour (k:=i) (x:=litTape A s z g) (α:=copyOf A s z g) rfl (dvd_zero _)
  exact e.trans (reads_back _ _ _ _)

theorem light_on (A : Bank) (s : Word) (z g : Hue) : litTape A s z g ∈ torch :=
  (lit_now (x:=litTape A s z g) (α:=copyOf A s z g) rfl 0).mpr (bright _ _ _ _)

theorem light_off (A : Bank) : beginTape A ∉ torch :=
  fun h => outside A ((lit_now (x:=beginTape A) (α:=reel (dark A)) rfl 0).mp h)

theorem lit_from (A : Bank) (t : ℕ) :
    nextBit^[5*t] (beginTape A) ∈ torch ↔ clear (reel (dark A) t) :=
  lit_now (x:=beginTape A) rfl _
end
end Lens

#print axioms Lens.torch_clopen
#print axioms Lens.screen_cont
#print axioms Lens.starts_marked
#print axioms Lens.lit_now
#print axioms Lens.no_extra
#print axioms Lens.read_colour
#print axioms Lens.grid_colour
#print axioms Lens.own_screen
#print axioms Lens.light_on
#print axioms Lens.light_off
#print axioms Lens.lit_from
