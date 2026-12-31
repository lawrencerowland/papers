import CheckReader
/-! A verified binary reader with 5 states. Zero exchanges the last two pairs. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Topology TopologicalSpace Filter
namespace Bits5
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
abbrev Q := Fin 5
abbrev I := Fin 4

def action (n : ℕ) (i : Q) : Q :=
  (if n = 0 then [0,3,4,1,2] else [1,2,1,1,2] : List Q).getD i.val 0
def output (q : Q) : Bool := (
  [false,false,true,false,true] : List Bool).getD q.val false
def input := normalReader (by decide : 1 < 2) action
def pairs := grouped input (by decide : 0 < 2)
def tape := readerWord input 0 output

def val (i : I) (q : Q) : Q :=
  (([[1,1,2,2,1],
   [3,4,3,3,4],
   [2,1,2,2,1],
   [4,4,3,3,4]] : List (List Q)).getD i.val []).getD q.val 0

def first (t : ℕ) : I := ([0,0,1,2] : List I).getD t 0
def shift (i : I) (t : ℕ) : I :=
  (([[0,0,3,0],
   [1,2,1,2],
   [2,2,1,2],
   [3,0,3,0]] : List (List I)).getD i.val []).getD t 0
def num (i : I) : ℕ := ([1,2,3,6] : List ℕ).getD i.val 0
def left (i : I) : I := ([3,2,2,3] : List I).getD i.val 0
def right (i : I) : I := ([0,1,0,1] : List I).getD i.val 0

theorem identity_pair : zeroDigit pairs = id := by
  have e : ∀ q : Q, zeroDigit pairs q = q := by decide
  exact funext e

theorem listing : range (compressed pairs) = range val := by
  apply check_columns identity_pair val first shift _ _ 2 num
  · decide
  · decide
  · decide

theorem gap : Inside.Strong (positiveDates (days tape)) ∧ days tape ∉ central := by
  have e : readerWord pairs 0 output = tape :=
    group_word (D:=input) (zero_start _ (by rfl)) _ output
  rw [←e]
  exact check_sides identity_pair val listing 0 output left right (by decide)

theorem example_five :
    ¬Uniform tape ∧ Inside.Strong (positiveDates (days tape)) ∧ days tape ∉ central := by
  have h := (gap_states (D:=input) (q:=0) (o:=output) (zero_start _ rfl) gap.1 gap.2).2
  rw [Fintype.card_fin] at h
  exact ⟨fun u => (by decide : ¬6 ≤ 5) (h u),gap⟩

end Bits5
end
end Lens

#print axioms Lens.Bits5.identity_pair
#print axioms Lens.Bits5.listing
#print axioms Lens.Bits5.gap
#print axioms Lens.Bits5.example_five
