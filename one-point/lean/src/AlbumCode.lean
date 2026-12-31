import SmallTag
/-! An additional index can ask for a compact palette described by the selected branch. Each vertex supplies an initial square of a countable list of colours. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}

abbrev Album := ℕ → Hue
abbrev Table (n : ℕ) := Fin (n+1) → Chips (n+1)
def table (n : ℕ) (h : Album) : Table n := fun i => take (n+1) (h i.val)
def number (n : ℕ) (h : Album) := (Fintype.equivFin (Table n) (table n h)).val
def unpack (n d : ℕ) : Table n :=
  (Fintype.equivFin (Table n)).symm ⟨d % Fintype.card (Table n),Nat.mod_lt _ Fintype.card_pos⟩

theorem returns_table (n : ℕ) (h : Album) : unpack n (number n h) = table n h := by
  let e := Fintype.equivFin (Table n)
  have t : (⟨number n h % Fintype.card (Table n),Nat.mod_lt _ Fintype.card_pos⟩ :
      Fin (Fintype.card (Table n))) = e (table n h) :=
    Fin.ext (Nat.mod_eq_of_lt (e (table n h)).isLt)
  rw [unpack,t]
  exact e.symm_apply_apply _

def lastMark (s : Word) (k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun j => s j = true)).sup id
def stage (s : Word) (k : ℕ) := (Nodes.node (lastMark s k)).1 - 1
def page (s : Word) (k : ℕ) := (Nodes.read (Nodes.node (lastMark s k)) (stage s k)).unpair.1
def showTable (n d r : ℕ) : Hue :=
  pad (unpack n d ⟨r % (n + 1),Nat.mod_lt _ (Nat.succ_pos _)⟩)
def render (s : Word) (k : ℕ) : Hue :=
  showTable (stage s k) (page s k) (row k)

theorem same_last (e : front k u = front k v) (d : j < k) :
    lastMark u.2.2.1 j = lastMark v.2.2.1 j := by
  have h : (Finset.range j).filter (fun n => u.2.2.1 n = true) =
      (Finset.range j).filter (fun n => v.2.2.1 n = true) := by
    apply Finset.filter_congr
    exact fun i p => by rw [(initial_part e).2.2.1 i ((Finset.mem_range.mp p).trans d)]
  rw [lastMark,lastMark,h]

theorem same_render (e : front k u = front k v) (d : j < k) :
    render u.2.2.1 j = render v.2.2.1 j := by
  unfold render page stage
  rw [same_last e d]

def special (u : Tag) (k : ℕ) :=
  u.1 = true ∧ pick u.2.2.1 (issue k) ∧ issue k = vault
theorem same_special (e : front k u = front k v) (d : j < k) :
    special u j ↔ special v j := by
  simp only [special,(initial_part e).1,same_pick e ((before _).1.trans_lt d)]
end
end Lens

#print axioms Lens.returns_table
#print axioms Lens.same_last
#print axioms Lens.same_render
#print axioms Lens.same_special
