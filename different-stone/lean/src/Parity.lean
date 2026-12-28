import Isolation
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm

/- The bound is attained with q experiments and q+1 raw readings.
   Each reading is used at most once per response. Colours may identify
   more than two readings, and multiplicities still agree. -/
open Finset Equiv Equiv.Perm
open scoped Classical
namespace Trays
variable {q : ℕ}

abbrev Table (q : ℕ) := Fin q → Fin (q+1)
abbrev Turn (q : ℕ) := Equiv.Perm (Fin (q+1))

def row (p : Turn q) : Table q := fun i => p i.castSucc

theorem row_injective : Function.Injective (row (q:=q)) := by
  intro p r h
  have left (i : Fin q) : p i.castSucc = r i.castSucc := congrFun h i
  apply Equiv.Perm.ext
  intro j
  refine Fin.lastCases ?_ left j
  obtain ⟨i,e⟩ := r.surjective (p (Fin.last q))
  by_cases hi : i = Fin.last q
  · rw [hi] at e
    exact e.symm
  obtain ⟨k,rfl⟩ := Fin.exists_castSucc_eq_of_ne_last hi
  exact False.elim (hi (p.injective ((left k).trans e)))

noncomputable def half (q : ℕ) (s : ℤˣ) : Finset (Turn q) :=
  univ.filter fun p => sign p = s

noncomputable def tray (q : ℕ) (s : ℤˣ) : Finset (Table q) :=
  (half q s).image row

theorem half_mem (p : Turn q) (s : ℤˣ) : p ∈ half q s ↔ sign p = s := by
  simp [half]

theorem half_flip {a b : Fin (q+1)} (ne : a ≠ b) (s : ℤˣ) {p : Turn q}
    (m : p ∈ half q s) : swap a b * p ∈ half q (-s) := by
  rw [half_mem,sign_mul,sign_swap ne,(half_mem p s).mp m]
  simp

theorem half_size {a b : Fin (q+1)} (ne : a ≠ b) (s : ℤˣ) :
    (half q s).card = (half q (-s)).card := by
  refine card_bij (fun p _ => swap a b * p) (fun _ h => half_flip ne s h) ?_ ?_
  · intro p _ r _ h
    exact mul_left_cancel h
  · intro r hr
    have m := half_flip ne (-s) hr
    rw [neg_neg] at m
    exact ⟨_,m,by change swap a b * (swap a b * r) = r; rw [←mul_assoc,swap_mul_self,one_mul]⟩

theorem opposite_sign (s : ℤˣ) : s ≠ -s := by
  rcases Int.units_eq_one_or s with rfl|rfl <;> decide

theorem different (q : ℕ) (s : ℤˣ) : Disjoint (tray q s) (tray q (-s)) := by
  apply disjoint_left.mpr
  intro w h k
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  obtain ⟨r,hr,e⟩ := mem_image.mp k
  obtain rfl := row_injective e
  exact opposite_sign s (((half_mem _ _).mp hp).symm.trans ((half_mem _ _).mp hr))

theorem collision (c : Fin (q+1) → Fin q) :
    ∃ a b, a ≠ b ∧ c a = c b :=
  Fintype.exists_ne_map_eq_of_card_lt c (by simp)

theorem balanced (hq : 0 < q) :
    (tray q 1).card = (tray q (-1)).card ∧
    2 * (tray q 1).card = (q+1).factorial := by
  obtain ⟨a,b,h,_⟩ := collision (q:=q) (fun _ => ⟨0,hq⟩)
  have e : (tray q 1).card = (tray q (-1)).card := by
    unfold tray
    rw [card_image_of_injective _ row_injective,card_image_of_injective _ row_injective]
    exact half_size h 1
  refine ⟨e,?_⟩
  have total : tray q 1 ∪ tray q (-1) = (univ : Finset (Turn q)).image row := by
    ext w
    constructor
    · intro hw
      rcases mem_union.mp hw with h1 | h2
      · exact image_subset_image (filter_subset _ _) h1
      · exact image_subset_image (filter_subset _ _) h2
    · intro hw
      obtain ⟨p,_,rfl⟩ := mem_image.mp hw
      rcases Int.units_eq_one_or (sign p) with l | r
      · exact mem_union_left _ (mem_image_of_mem _ ((half_mem p _).mpr l))
      · exact mem_union_right _ (mem_image_of_mem _ ((half_mem p _).mpr r))
  rw [two_mul]
  calc
    _ = (tray q 1).card + (tray q (-1)).card := by rw [e]
    _ = _ := (card_union_of_disjoint (different q 1)).symm
    _ = _ := by rw [total,card_image_of_injective _ row_injective,card_univ,
                      Fintype.card_perm,Fintype.card_fin]

theorem swap_same {a b : Fin (q+1)} {c : Fin (q+1) → Fin q}
    (e : c a = c b) (x : Fin (q+1)) : c (swap a b x) = c x := by
  rw [swap_apply_def]
  split
  · rename_i h; rw [h,e]
  split
  · rename_i h; rw [h,e]
  rfl

theorem compatible (s : ℤˣ) : Covers q (tray q s) (tray q (-s)) := by
  intro c w hw
  obtain ⟨a,b,h,e⟩ := collision c
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
  exact ⟨_,mem_image_of_mem row (half_flip h s hp),fun i => swap_same e (row p i)⟩

theorem exact_tally (s : ℤˣ) (c : Fin (q+1) → Fin q) (u : Fin q → Fin q) :
    ((tray q s).filter fun w => c ∘ w = u).card =
    ((tray q (-s)).filter fun w => c ∘ w = u).card := by
  obtain ⟨a,b,h,e⟩ := collision c
  let f := fun w : Table q => (swap a b) ∘ w
  have twice (w : Table q) : f (f w) = w := by
    funext x
    simp [f]
  have maps (t : ℤˣ) (w : Table q)
      (hw : w ∈ (tray q t).filter fun z => c ∘ z = u) :
      f w ∈ (tray q (-t)).filter fun z => c ∘ z = u := by
    obtain ⟨m,v⟩ := mem_filter.mp hw
    apply mem_filter.mpr
    constructor
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp m
      exact mem_image.mpr ⟨_,half_flip h t hp,rfl⟩
    · rw [←v]
      exact funext (fun i => swap_same e (w i))
  refine card_bij (fun w _ => f w) (maps s) ?_ ?_
  · intro w _ z _ eq
    exact (twice w).symm.trans ((congrArg f eq).trans (twice z))
  · intro w hw
    have m := maps (-s) w hw
    rw [neg_neg] at m
    exact ⟨f w,m,twice w⟩

theorem sharp (hq : 0 < q) :
    ∃ A B : Finset (Table q), A.Nonempty ∧ Disjoint A B ∧ Covers q A B ∧ Covers q B A ∧
      A.card = B.card ∧ 2 * A.card = (q+1).factorial ∧
      ∀ c : Fin (q+1) → Fin q, ∀ u : Fin q → Fin q,
        (A.filter fun w => c ∘ w = u).card = (B.filter fun w => c ∘ w = u).card := by
  obtain ⟨e,v⟩ := balanced hq
  refine ⟨tray q 1,tray q (-1),?_,different q 1,compatible 1,?_,e,v,exact_tally 1⟩
  · exact ⟨_,mem_image_of_mem row ((half_mem (1 : Turn q) _).mpr sign_one)⟩
  · simpa only [neg_neg] using (compatible (q:=q) (-1))

end Trays

#print axioms Trays.row_injective
#print axioms Trays.half_mem
#print axioms Trays.half_flip
#print axioms Trays.half_size
#print axioms Trays.opposite_sign
#print axioms Trays.different
#print axioms Trays.collision
#print axioms Trays.balanced
#print axioms Trays.swap_same
#print axioms Trays.compatible
#print axioms Trays.exact_tally
#print axioms Trays.sharp
