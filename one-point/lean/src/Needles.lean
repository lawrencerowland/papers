import Hue
/-! A row of separated marks converging to a distal limit. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter


abbrev RowLabel := Bool × Hue × Hue

def seedLabel : RowLabel := (false,0,0)
def fibreLabel (g : Hue) : RowLabel := (true,0,g)
def tailBits (i : ℕ) : Hue := fun j => if j=0 ∨ i<j then 1 else 0
def pin (i : ℕ) : RowLabel := (true,dot i,tailBits i)
def limitLabel := fibreLabel (dot 0)
def panelRow := range fibreLabel ∪ range pin
def lastDiff (k : ℕ) (g h : Hue) :=
  g k ≠ h k ∧ ∀ j, k < j → g j = h j

variable {k l i j a b r n m t : ℕ} {g h : Hue} {y z : RowLabel} {F G : RowLabel → RowLabel}

theorem pin_last (u : i < k) : lastDiff k (tailBits i) (tailBits k) := by
  have c : 0 < k := Nat.zero_lt_of_lt u
  constructor
  · simp [tailBits,u,c.ne']
  · intro j d
    simp [tailBits,d,u.trans d]

theorem limit_last : lastDiff 0 seedLabel.2.2 limitLabel.2.2 := by
  constructor
  · simp [seedLabel,limitLabel,fibreLabel,dot]
  · intro j d
    simp [seedLabel,limitLabel,fibreLabel,dot,d.ne']

theorem pin_colour (i : ℕ) : dot i ≠ 0 := by
  intro h
  have d := congrFun h i
  simp [dot] at d

theorem row_lit (p : z ∈ panelRow) : z.1 = true := by
  rcases p with ⟨g,rfl⟩ | ⟨i,rfl⟩ <;> rfl

theorem row_unique (c : z ∈ panelRow) (h : z.2.1 = dot i) : z = pin i := by
  rcases c with ⟨g,rfl⟩ | ⟨j,rfl⟩
  · exact (pin_colour i h.symm).elim
  · exact congrArg pin (dot_inj h)

theorem pins_converge : Tendsto pin atTop (𝓝 limitLabel) := by
  have a : Tendsto dot atTop (𝓝 (0 : Hue)) := by
    rw [tendsto_pi_nhds]
    intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop j] with i u
    simp [dot,u.ne]
  have b : Tendsto tailBits atTop (𝓝 (dot 0)) := by
    rw [tendsto_pi_nhds]
    intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop j] with i u
    simp [tailBits,dot,not_lt.mpr u]
  exact tendsto_const_nhds.prod_mk_nhds (a.prod_mk_nhds b)

theorem compact_row : IsCompact panelRow := by
  have a : IsCompact (range fibreLabel) :=
    isCompact_range (continuous_const.prod_mk (continuous_const.prod_mk continuous_id))
  have b : IsCompact (insert limitLabel (range pin)) :=
    pins_converge.isCompact_insert_range
  have d : limitLabel ∈ range fibreLabel := ⟨dot 0,rfl⟩
  rw [panelRow,← insert_eq_of_mem d,insert_union,← union_insert]
  exact a.union b
end
end Lens

#print axioms Lens.pin_last
#print axioms Lens.limit_last
#print axioms Lens.pin_colour
#print axioms Lens.row_lit
#print axioms Lens.row_unique
#print axioms Lens.pins_converge
#print axioms Lens.compact_row
