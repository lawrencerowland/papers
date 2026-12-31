import CheckReader
/-! A verified binary reader with 6 states. Zero exchanges the last two pairs. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Topology TopologicalSpace Filter
namespace Bits6
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
abbrev Q := Fin 6
abbrev I := Fin 26

def action (n : ℕ) (i : Q) : Q :=
  (if n = 0 then [0,1,4,5,2,3] else [3,2,0,1,2,3] : List Q).getD i.val 0
def output (q : Q) : Bool := (
  [false,false,false,true,false,true] : List Bool).getD q.val false
def input := normalReader (by decide : 1 < 2) action
def pairs := grouped input (by decide : 0 < 2)
def tape := readerWord input 0 output

def val (i : I) (q : Q) : Q :=
  (([[3,2,2,3,0,1],
   [5,4,0,1,4,5],
   [1,0,3,2,0,1],
   [3,2,2,3,3,2],
   [1,0,0,1,5,4],
   [2,3,3,2,1,0],
   [5,4,5,4,4,5],
   [1,0,1,0,0,1],
   [2,3,3,2,3,2],
   [4,5,1,0,5,4],
   [0,1,2,3,1,0],
   [1,0,0,1,1,0],
   [2,3,3,2,2,3],
   [4,5,5,4,5,4],
   [0,1,1,0,1,0],
   [0,1,1,0,4,5],
   [2,3,2,3,3,2],
   [4,5,4,5,5,4],
   [0,1,0,1,1,0],
   [3,2,2,3,2,3],
   [4,5,5,4,4,5],
   [0,1,1,0,0,1],
   [5,4,4,5,4,5],
   [1,0,0,1,0,1],
   [3,2,3,2,2,3],
   [5,4,4,5,5,4]] : List (List Q)).getD i.val []).getD q.val 0

def first (t : ℕ) : I := ([0,0,1,2] : List I).getD t 0
def shift (i : I) (t : ℕ) : I :=
  (([[0,3,4,5],
   [1,2,6,7],
   [2,8,9,10],
   [3,3,11,12],
   [4,5,13,14],
   [5,12,15,0],
   [6,7,6,7],
   [7,16,17,18],
   [8,8,14,19],
   [9,10,17,18],
   [10,19,1,2],
   [11,12,20,21],
   [12,12,21,3],
   [13,14,13,14],
   [14,19,22,23],
   [15,0,22,23],
   [16,16,18,24],
   [17,18,17,18],
   [18,24,6,7],
   [19,19,23,8],
   [20,21,20,21],
   [21,3,25,11],
   [22,23,22,23],
   [23,8,13,14],
   [24,24,7,16],
   [25,11,25,11]] : List (List I)).getD i.val []).getD t 0
def num (i : I) : ℕ := ([1,2,3,5,6,7,10,11,13,14,15,22,23,26,27,30,45,46,47,55,90,91,110,111,183,366] : List ℕ).getD i.val 0
def left (i : I) : I := ([3,6,0,3,0,0,6,0,0,0,6,0,0,0,19,3,6,0,6,19,3,3,19,0,0,0] : List I).getD i.val 0
def right (i : I) : I := ([16,20,0,16,0,0,20,0,0,0,10,0,0,0,14,14,16,0,14,16,20,14,20,0,0,0] : List I).getD i.val 0

theorem identity_pair : zeroDigit pairs = id := by
  have e : ∀ q : Q, zeroDigit pairs q = q := by decide
  exact funext e

theorem listing : range (compressed pairs) = range val := by
  apply check_columns identity_pair val first shift _ _ 5 num
  · decide
  · decide
  · decide

theorem gap : Inside.Strong (positiveDates (days tape)) ∧ days tape ∉ central := by
  have e : readerWord pairs 0 output = tape :=
    group_word (D:=input) (zero_start _ (by rfl)) _ output
  rw [←e]
  exact check_sides identity_pair val listing 0 output left right (by decide)

def reset (q : Q) : ℕ := ([15,3,2,11,1,7] : List ℕ).getD q.val 0

theorem example_six :
    Uniform tape ∧ Inside.Strong (positiveDates (days tape)) ∧ days tape ∉ central := by
  refine ⟨?_,gap⟩
  have e : readerWord pairs 0 output = tape :=
    group_word (D:=input) (zero_start _ (by rfl)) _ output
  rw [←e]
  exact restore_words (identity_first identity_pair 0) 5 reset (by decide) output

end Bits6
end
end Lens

#print axioms Lens.Bits6.identity_pair
#print axioms Lens.Bits6.listing
#print axioms Lens.Bits6.gap
#print axioms Lens.Bits6.example_six
