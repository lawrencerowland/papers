import Isolation
import Mathlib.Data.Fintype.Pi

/- Equal case of the isolation bound. Basic frequency facts. -/
open Finset
open scoped Classical BigOperators
namespace Trays
namespace Rigidity
variable {X V : Type*} {q : ℕ} {S F : Finset (X → V)} {D : Finset V}
  {a b : V} {I J : Set X} {x y : X} {w z : X → V}

structure Tight (q : ℕ) (S : Finset (X → V)) : Prop where
  many : 0 < q
  size : S.card = (q+1).factorial
  hidden : ¬Alone q S

def Moves (S : Finset (X → V)) (x : X) : Prop :=
  ∃ w ∈ S, ∃ z ∈ S, w x ≠ z x

noncomputable def seen (S : Finset (X → V)) (x : X) :=
  S.image (fun w => w x)

noncomputable def rows (S : Finset (X → V)) (x : X) (b : V) :=
  S.filter fun w => w x = b

def Varies (S : Finset (X → V)) (a : V) := 1 < (patterns a S).card

def Uniform (S : Finset (X → V)) (D : Finset V) : Prop :=
  ∀ x, Moves S x → seen S x = D

def Blocks (S : Finset (X → V)) : Prop :=
  ∀ x y, Moves S x → Moves S y →
    ∀ w ∈ S, w x = w y → ∀ z ∈ S, z x = z y

theorem seen_mem (hw : w ∈ S) (x : X) : w x ∈ seen S x :=
  mem_image_of_mem (fun w => w x) hw

theorem mem_seen : a ∈ seen S x ↔ ∃ w ∈ S, w x = a := mem_image

theorem fixed (h : ¬Moves S x) (hw : w ∈ S) (hz : z ∈ S) : w x = z x :=
  by_contradiction fun ne => h ⟨w,hw,z,hz,ne⟩

theorem moves_iff : Moves S x ↔ 1 < (seen S x).card := by
  rw [one_lt_card]
  constructor
  · rintro ⟨u,hu,v,hv,ne⟩
    exact ⟨_,seen_mem hu x,_,seen_mem hv x,ne⟩
  · rintro ⟨_,h,_,k,ne⟩
    obtain ⟨u,hu,rfl⟩ := mem_seen.mp h
    obtain ⟨v,hv,rfl⟩ := mem_seen.mp k
    exact ⟨u,hu,v,hv,ne⟩

theorem at_place (h : places a w = places a z) (x : X) : w x = a ↔ z x = a := by
  change x ∈ places a w ↔ x ∈ places a z
  rw [h]

theorem change_at (v : Moves S x) (m : a ∈ seen S x) : Varies S a := by
  obtain ⟨u,hu,rfl⟩ := mem_seen.mp m
  obtain ⟨b,hb,ne⟩ := exists_mem_ne (moves_iff.mp v) (u x)
  obtain ⟨z,hz,rfl⟩ := mem_seen.mp hb
  refine one_lt_card.mpr ⟨_,mem_image_of_mem _ hu,_,mem_image_of_mem _ hz,?_⟩
  exact fun eq => ne ((at_place eq x).mp rfl)

theorem diff_here (h : 1 < S.card) : ∃ x, Moves S x := by
  obtain ⟨w,hw,z,hz,ne⟩ := one_lt_card.mp h
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ne
  exact ⟨x,w,hw,z,hz,hx⟩

theorem Tight.ne (t : Tight q S) : S.Nonempty :=
  card_pos.mp (t.size.symm ▸ Nat.factorial_pos _)

theorem Tight.two (t : Tight q S) : 1 < S.card := by
  rw [t.size]
  exact (Nat.factorial_lt (n:=1) (by decide)).mpr (Nat.succ_lt_succ t.many)

theorem Tight.le (t : Tight q S) (a : V) (hi : I ∈ patterns a S) :
    q.factorial ≤ (part a I S).card := by
  cases q with
  | zero => exact (t.many.false.elim)
  | succ r =>
    by_cases e : r = 0
    · subst r
      exact card_pos.mpr (part_ne hi)
    exact factorial_bound (show 0 < r by omega) (part_ne hi) (part_hidden a I t.hidden)

theorem Tight.pattern_count (t : Tight q S) (v : Varies S a) :
    (patterns a S).card = q+1 := by
  have l : q < (patterns a S).card := by
    by_contra! h
    obtain ⟨I,hi,low⟩ := exists_minimal (patterns a S) (t.ne.image _)
    have r := smaller v I
    rw [t.size] at r
    exact t.hidden (lift_alone h hi low (by
      by_contra no
      exact (not_le_of_gt r) (factorial_bound t.many (part_ne hi) no)))
  have u : (patterns a S).card * q.factorial ≤ (q+1) * q.factorial := by
    calc
      _ = ∑ _I ∈ patterns a S, q.factorial := by simp
      _ ≤ ∑ I ∈ patterns a S, (part a I S).card :=
          sum_le_sum fun _ hi => t.le a hi
      _ = _ := by rw [part_total,t.size,Nat.factorial_succ]
  exact Nat.le_antisymm (le_of_not_gt (fun h =>
    (not_lt_of_ge u) (Nat.mul_lt_mul_of_pos_right h (Nat.factorial_pos _)))) l

theorem Tight.sizes (t : Tight q S) (v : Varies S a) (hi : I ∈ patterns a S) :
    (part a I S).card = q.factorial := by
  refine le_antisymm ?_ (t.le a hi)
  by_contra! gt
  have lt : ∑ _I ∈ patterns a S, q.factorial <
      ∑ J ∈ patterns a S, (part a J S).card :=
    sum_lt_sum (fun _ h => t.le a h) ⟨I,hi,gt⟩
  rw [part_total,t.size,Nat.factorial_succ,sum_const_nat (m:=q.factorial)
     (fun _ _ => rfl),t.pattern_count v] at lt
  exact lt_irrefl _ lt

theorem Tight.slice (t : Tight q S) (hq : 2 ≤ q) (v : Varies S a)
    (hi : I ∈ patterns a S) : Tight (q-1) (part a I S) := by
  refine ⟨by omega,by rw [show q-1+1=q by omega,t.sizes v hi],?_⟩
  exact part_hidden _ _ (q:=q-1) (by rw [show q-1+1=q by omega]; exact t.hidden)

theorem row_contains (_s : w ∈ S) (x : X) :
    part (w x) (places (w x) w) S ⊆ rows S x (w x) := by
  intro z h
  obtain ⟨m,eq⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨m,(at_place eq x).mpr rfl⟩

theorem row_cost (t : Tight q S) (m : a ∈ seen S x) :
    q.factorial ≤ (rows S x a).card := by
  obtain ⟨u,hu,rfl⟩ := mem_seen.mp m
  exact le_trans (t.le (u x) (mem_image_of_mem _ hu)) (card_le_card (row_contains hu x))

theorem rows_sum (S : Finset (X → V)) (x : X) :
    ∑ a ∈ seen S x, (rows S x a).card = S.card := by
  exact (sum_card_fiberwise_eq_card_filter S (seen S x) (fun w => w x)).trans
    (congrArg card (filter_true_of_mem (fun _ hw => seen_mem hw x)))

theorem width (t : Tight q S) (x : X) : (seen S x).card ≤ q+1 := by
  by_contra! gt
  have lt := Nat.mul_lt_mul_of_pos_right gt (Nat.factorial_pos q)
  apply not_le_of_gt lt
  calc
    _ = ∑ _a ∈ seen S x, q.factorial := by simp
    _ ≤ ∑ a ∈ seen S x, (rows S x a).card := sum_le_sum (fun _ h => row_cost t h)
    _ = _ := by rw [rows_sum,t.size,Nat.factorial_succ]

theorem at_width (t : Tight q S) (n : (seen S x).card = q+1)
    (s : w ∈ S) (r : z ∈ S) (e : w x = z x) : places (w x) w = places (w x) z := by
  have v : Moves S x := moves_iff.mpr (n.symm ▸ Nat.succ_lt_succ t.many)
  have le : (rows S x (w x)).card ≤ q.factorial := by
    by_contra! gt
    have lt : ∑ _a ∈ seen S x, q.factorial <
        ∑ a ∈ seen S x, (rows S x a).card :=
      sum_lt_sum (fun _ h => row_cost t h) ⟨w x,seen_mem s x,gt⟩
    rw [rows_sum,t.size,Nat.factorial_succ,sum_const_nat (m:=q.factorial)
       (fun _ _ => rfl),n] at lt
    exact lt_irrefl _ lt
  have eq := eq_of_subset_of_card_le (row_contains s x)
    (le.trans (t.sizes (change_at v (seen_mem s x)) (mem_image_of_mem _ s)).symm.le)
  have m : z ∈ rows S x (w x) := mem_filter.mpr ⟨r,e.symm⟩
  rw [←eq] at m
  exact (mem_filter.mp m).2.symm

end Rigidity
end Trays

#print axioms Trays.Rigidity.seen_mem
#print axioms Trays.Rigidity.mem_seen
#print axioms Trays.Rigidity.fixed
#print axioms Trays.Rigidity.moves_iff
#print axioms Trays.Rigidity.at_place
#print axioms Trays.Rigidity.change_at
#print axioms Trays.Rigidity.diff_here
#print axioms Trays.Rigidity.Tight.ne
#print axioms Trays.Rigidity.Tight.two
#print axioms Trays.Rigidity.Tight.le
#print axioms Trays.Rigidity.Tight.pattern_count
#print axioms Trays.Rigidity.Tight.sizes
#print axioms Trays.Rigidity.Tight.slice
#print axioms Trays.Rigidity.row_contains
#print axioms Trays.Rigidity.row_cost
#print axioms Trays.Rigidity.rows_sum
#print axioms Trays.Rigidity.width
#print axioms Trays.Rigidity.at_width
