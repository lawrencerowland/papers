import LimitedOrders
/-! At an accurate joint return the extra light is off on every specified initial segment of pins and on the whole fibre. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {K : Set RowState} {s v : Dressed} {i j k n m d t : ℕ} {g h : Hue} {a b : Badge}
variable {U V : Set RowState} {r l a₀ : ℕ}

def studs (i : ℕ) := rowInit (bare (pin i))
def baseRow := rowInit (bare seedLabel)
def closeRow (m : ℕ) := recordRow m ⁻¹' (recordRow m '' rowSet)

theorem closeRow_open (m : ℕ) : IsOpen (closeRow m) :=
  (isOpen_discrete _).preimage (record_cont _)

theorem closeRow_all (m : ℕ) : rowSet ⊆ closeRow m := subset_preimage_image _ _

theorem keep_low (u : K ⊆ rowSet) (c : Chorus.carries rowStep baseRow K)
    (l : 2 ≤ m) (z : 0 < t) (g : MapsTo (rowStep^[t]) K (closeRow m))
    (p : i < m) : rowStep^[t] (studs i) ∉ lightCut := by
  obtain ⟨F,d,_,f,_,h⟩ := tiles_positive t z (Nat.lt_two_pow t)
  let v := (F (fibreLabel 0)).2.1
  have b : ∀ i, ∃ s ∈ dressedRow, take m s.1.2.1 = take m (v + dot i) ∧
      take m s.2.val = take m (showBadge (rowStep^[t] (studs i))) := by
    intro i
    obtain ⟨_,⟨s,a,rfl⟩,x⟩ := g (every_pin u c i)
    have w := f.colour (pin i) (fibreLabel 0) rfl
    change (F (pin i)).2.1 - v = dot i - 0 at w
    rw [sub_zero] at w
    have r := (sub_eq_iff_eq_add.mp w).trans (add_comm _ _)
    refine ⟨s,a,?_,congrArg Prod.snd x⟩
    simp only [recordRow,row_advance,Nat.add_zero,sequenceOf,h,printBadge,bare,r,
      Prod.mk.injEq] at x
    exact x.1
  intro a
  obtain ⟨s,w,r,q⟩ := b i
  have e : s.2 ≠ blankBadge := by
    intro k
    have j := (sees _).mp q 0 (by omega)
    rw [k] at j
    exact a j.symm
  let j₀ : ℕ := if i = 0 then 1 else 0
  have v : j₀ < m ∧ i ≠ j₀ := by dsimp only [j₀];split <;> omega
  obtain ⟨y,k,o,_⟩ := b j₀
  exact two_misses w k e p v.1 v.2 r o

theorem fibre_dim (u : K ⊆ rowSet) (c : Chorus.carries rowStep baseRow K)
    (l : 2 ≤ m) (z : 0 < t) (g : MapsTo (rowStep^[t]) K (closeRow m))
    (w : s ∈ dressedRow) (e : s.1.2.1 = 0) :
    rowStep^[t] (rowInit s) ∉ lightCut := by
  have b := keep_low u c l z g (i:=0) (by omega)
  intro a
  apply b
  change showBadge _ 0 ≠ 0 at a
  rw [after_blank w e z] at a
  exact a

theorem high_dim {F : RowLabel → RowLabel} (p : 0 < d) (f : Motion F)
    (h : ∀ v : Dressed, sequenceOf v t = printBadge d (F v.1)) (b : reach d ≤ i)
    (q : rowStep^[t] (studs 0) ∉ lightCut) : rowStep^[t] (studs i) ∉ lightCut := by
  let g := (F (fibreLabel 0)).2.1
  have e (j : ℕ) : (F (pin j)).2.1 = dot j + g := by
    have w := f.colour (pin j) (fibreLabel 0) rfl
    change (F (pin j)).2.1 - g = dot j - 0 at w
    rw [sub_zero] at w
    exact sub_eq_iff_eq_add.mp w
  have a : showBadge (rowStep^[t] (studs i)) = showBadge (rowStep^[t] (studs 0)) := by
    simp only [studs,showBadge,row_advance,Nat.add_zero,h,printBadge,bare,e,badge,
      badgeCode_add,high_quiet b,badgeCode_quiet p,zero_add]
  intro u
  change showBadge _ 0 ≠ 0 at u
  rw [a] at u
  exact q u
end
end Lens

#print axioms Lens.closeRow_open
#print axioms Lens.closeRow_all
#print axioms Lens.keep_low
#print axioms Lens.fibre_dim
#print axioms Lens.high_dim
