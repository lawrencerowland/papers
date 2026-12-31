import Complete
import Prescribed
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.ClopenBox
/-! An infinite colour is a point of a compact metrizable group. Its first n digits form a finite abelian group. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter


abbrev Digit := ZMod 2
instance digitTop : TopologicalSpace Digit := ⊥
instance digitDiscrete : DiscreteTopology Digit := ⟨rfl⟩
instance digitGroup : TopologicalAddGroup Digit :=
  { continuous_add := continuous_of_discreteTopology
    continuous_neg := continuous_of_discreteTopology }

abbrev Hue := ℕ → Digit
abbrev Chips (n : ℕ) := Fin n → Digit
abbrev Bank := ℕ → Graph
abbrev Shade := Set Hue

def take (n : ℕ) : Hue →+ Chips n where
  toFun := fun x i => x i.val
  map_zero' := rfl
  map_add' _ _ := rfl

def pad {n : ℕ} (z : Chips n) : Hue := fun i => if e : i < n then z ⟨i,e⟩ else 0

variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}

theorem take_at (x : Hue) (i : Fin n) : take n x i = x i.val := rfl

theorem take_pad (z : Chips n) : take n (pad z) = z := by
  funext i
  rw [take_at,pad,dif_pos i.isLt]

theorem sees (x : Hue) : take n y = take n x ↔ ∀ i < n, y i = x i := by
  constructor
  · exact fun v i u => congrFun v ⟨i,u⟩
  · exact fun v => funext fun i => v i i.isLt

theorem lower (h : l ≤ n) (w : take n x = take n y) : take l x = take l y :=
  (sees _).mpr fun i a => (sees _).mp w i (a.trans_le h)

theorem take_cont (n : ℕ) : Continuous (take n) :=
  continuous_pi fun i => continuous_apply i.val

theorem questions : ∃ Q : ℕ → Shade, (∀ i, IsClopen (Q i)) ∧ ∀ V, IsClopen V → ∃ i, Q i = V := by
  haveI : Countable (Clopens Hue) := Clopens.countable_iff_second_countable.mpr inferInstance
  obtain ⟨f,u⟩ := exists_surjective_nat (Clopens Hue)
  refine ⟨fun i => (f i : Set Hue),fun i => (f i).isClopen,fun V h => ?_⟩
  obtain ⟨i,r⟩ := u ⟨V,h⟩
  exact ⟨i,congrArg (fun u : Clopens Hue => (u : Shade)) r⟩

def ask (i : ℕ) : Shade := if i.unpair.1 = 0 then choose questions i.unpair.2 else ∅
theorem clopen (i : ℕ) : IsClopen (ask i) := by
  rw [ask]
  split
  · exact (choose_spec questions).1 _
  · exact isClopen_empty
theorem named (o : IsClopen V) : ∃ i, ask i = V := by
  obtain ⟨i,rfl⟩ := (choose_spec questions).2 _ o
  exact ⟨Nat.pair 0 i,by simp [ask]⟩

theorem colours : ∃ f : ℕ → Hue, ∀ n, ∀ x, ∃ j, take n (f j) = take n x := by
  obtain ⟨g,v⟩ := exists_surjective_nat (Σ n, Chips n)
  refine ⟨fun i => pad (g i).2,fun n x => ?_⟩
  obtain ⟨j,w⟩ := v ⟨n,take n x⟩
  exact ⟨j,by dsimp only;rw [w];exact take_pad _⟩

def dot (i : ℕ) : Hue := fun j => if j=i then 1 else 0

def sample (j : ℕ) := if j.unpair.1 = 0 then choose colours j.unpair.2 else dot j.unpair.2

theorem sampled (n : ℕ) (x : Hue) : ∃ j, take n (sample j) = take n x := by
  obtain ⟨j,w⟩ := choose_spec colours n x
  exact ⟨Nat.pair 0 j,by simpa [sample] using w⟩

def spots (n : ℕ) := range (fun j : Fin (n+1) => dot j.val)
def vault := Nat.pair 2 0
def challenge (i : ℕ) := if ask i = ∅ then
  (if i = vault then ∅ else spots i.unpair.2) else ask i
theorem reserved : challenge vault = ∅ := by simp [challenge,ask,vault]
theorem ordinary (e : x ∈ challenge i) : i ≠ vault := by
  rintro rfl
  rw [reserved] at e
  exact e

theorem usual (e : (ask i).Nonempty) : challenge i = ask i := if_neg e.ne_empty
theorem included (i : ℕ) : ask i ⊆ challenge i := by
  rw [challenge]
  split
  · next e => rw [e];exact empty_subset _
  · exact Subset.rfl

def key (n : ℕ) := Nat.pair 1 n

theorem indexed (n : ℕ) : challenge (key n) = spots n := by simp [challenge,ask,key,vault]

theorem dot_inj : Injective dot := by
  intro i j h
  by_contra v
  have e := congrFun h i
  simp [dot,v] at e

theorem has_spots (n : ℕ) : dot 0 ∈ spots n :=
  ⟨⟨0,Nat.succ_pos _⟩,rfl⟩

theorem filled (i : ℕ) (r : i ≠ vault) : (challenge i).Nonempty := by
  rw [challenge]
  split
  · exact ⟨_,has_spots _⟩
  · next e => exact nonempty_iff_ne_empty.mpr e

end
end Lens

#print axioms Lens.take_at
#print axioms Lens.take_pad
#print axioms Lens.sees
#print axioms Lens.lower
#print axioms Lens.take_cont
#print axioms Lens.questions
#print axioms Lens.clopen
#print axioms Lens.named
#print axioms Lens.colours
#print axioms Lens.sampled
#print axioms Lens.reserved
#print axioms Lens.ordinary
#print axioms Lens.usual
#print axioms Lens.included
#print axioms Lens.indexed
#print axioms Lens.dot_inj
#print axioms Lens.has_spots
#print axioms Lens.filled
