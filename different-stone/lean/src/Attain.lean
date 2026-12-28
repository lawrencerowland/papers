import Square
import Parity
import Mathlib.Data.Finset.Prod

/- Sharp upper bounds. For a single omitted word use a candidate for
   each edge. For incomparable trays give each of two first readings
   its own edge set on the other letters. -/
open Equiv
open Finset
open scoped Classical BigOperators
namespace Trays
namespace Partial
open Rigidity
variable {X V : Type*} {q : ℕ} {A B : Finset (X → V)} {w z : X → V}
  {x : X} {a b : V}

-- Use the same classical equality on response tables as in the lower bound.
noncomputable local instance (priority := 2000) tableEq {U T : Type*} : DecidableEq (U → T) :=
  fun _ _ => Classical.propDecidable _
section
variable [LinearOrder V]

def edges (K : Finset V) : Finset (V × V) := K.offDiag.filter fun e => e.1 < e.2

theorem edge_mem {K : Finset V} {u v : V} :
    (u,v) ∈ edges K ↔ u ∈ K ∧ v ∈ K ∧ u < v := by
  rw [edges,mem_filter,mem_offDiag]
  exact ⟨fun ⟨⟨l,r,_⟩,m⟩ => ⟨l,r,m⟩,fun ⟨l,r,m⟩ => ⟨⟨l,r,m.ne⟩,m⟩⟩

theorem edge_card (K : Finset V) :
    2 * (edges K).card + K.card = K.card * K.card := by
  let rev := K.offDiag.filter fun e => ¬e.1 < e.2
  have eq : (edges K).card = rev.card := by
    refine card_bij (fun e _ => (e.2,e.1)) ?_ ?_ ?_
    · rintro ⟨u,v⟩ h
      obtain ⟨a,b,c⟩ := edge_mem.mp h
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨b,a,c.ne.symm⟩,not_lt_of_ge c.le⟩
    · rintro ⟨u,v⟩ _ ⟨r,s⟩ _ h
      exact Prod.swap_injective h
    · rintro ⟨u,v⟩ h
      obtain ⟨m,n⟩ := mem_filter.mp h
      obtain ⟨l,r,ne⟩ := mem_offDiag.mp m
      exact ⟨(v,u),edge_mem.mpr ⟨r,l,lt_of_le_of_ne (le_of_not_gt n) ne.symm⟩,rfl⟩
  have tot : (edges K).card + rev.card = K.offDiag.card :=
    filter_card_add_filter_neg_card_eq_card _
  rw [offDiag_card] at tot
  have le : K.card ≤ K.card * K.card := by
    by_cases h : K.card = 0
    · simp [h]
    exact Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem same_edge (K : Finset V) (c : V → Fin q) (n : q < K.card) :
    ∃ u v, (u,v) ∈ edges K ∧ c u = c v := by
  obtain ⟨u,l,v,r,d,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s:=K) (t:=univ) (f:=c) (by simpa using n) (fun _ _ => mem_univ _)
  rcases lt_or_gt_of_ne d with h|h
  · exact ⟨u,v,edge_mem.mpr ⟨l,r,h⟩,e⟩
  · exact ⟨v,u,edge_mem.mpr ⟨r,l,h⟩,e.symm⟩

noncomputable def exchanged (K : Finset V) : Finset (V → V) :=
  (edges K).image fun e => (swap e.1 e.2 : V → V)

theorem exact_not_exchanged (K : Finset V) : id ∉ exchanged K := by
  intro m
  obtain ⟨⟨u,v⟩,e,r⟩ := mem_image.mp m
  have h := (edge_mem.mp e).2.2
  exact h.ne.symm (by simpa using congrFun r u)

theorem keep (u v : V) {c : V → Fin q} (e : c u = c v) (x : V) :
    c (swap u v x) = c x := by
  rw [swap_apply_def]
  split
  · rename_i h; rw [h,e]
  split
  · rename_i h; rw [h,e]
  rfl

theorem one_sharp (hq : 0 < q) (K : Finset V) (n : K.card = q+1) :
    id ∉ exchanged K ∧ Covers q {id} (exchanged K) ∧
    2 * (exchanged K).card = q*(q+1) := by
  have no := exact_not_exchanged K
  have h : Covers q {id} (exchanged K) := by
    intro c w hw
    obtain rfl := mem_singleton.mp hw
    obtain ⟨u,v,m,e⟩ := same_edge K c (by omega)
    exact ⟨_,mem_image_of_mem _ m,keep u v e⟩
  refine ⟨no,h,le_antisymm ?_ (one hq h (mem_singleton_self _) no)⟩
  have le : (exchanged K).card ≤ (edges K).card := card_image_le
  have count := edge_card K
  rw [n] at count
  nlinarith

def tagged (v : V) (f : V → V) : Option V → V
  | none => v
  | some x => f x

variable [Fintype V]
noncomputable def changes (a : V) :=
  (exchanged (univ.erase a)).image (tagged a)

noncomputable def sample (a b : V) :=
  ((univ.erase b).image fun v => tagged v id) ∪ (changes a ∪ changes b)

theorem here (d : a ≠ b) : tagged a id ∈ sample a b :=
  mem_union_left _ (mem_image_of_mem (fun v => tagged v id) (mem_erase.mpr ⟨d,mem_univ _⟩))

theorem altered (u a : V) : tagged u id ∉ changes a := by
  intro h
  obtain ⟨f,hf,eq⟩ := mem_image.mp h
  have k : f = id := funext (fun x => congrFun eq (some x))
  exact exact_not_exchanged _ (k ▸ hf)

theorem away (a b : V) : tagged a id ∉ sample b a := by
  intro h
  rcases mem_union.mp h with h0|h1
  · obtain ⟨v,hv,e⟩ := mem_image.mp h0
    exact (mem_erase.mp hv).1 (congrFun e none)
  · rcases mem_union.mp h1 with left|right
    · exact altered _ _ left
    · exact altered _ _ right

theorem combo (d : a ≠ b) : tagged a id ∈ sample a b \ sample b a :=
  mem_sdiff.mpr ⟨here d,away a b⟩

theorem repair (n : Fintype.card V = q+1) (a b : V) (c : V → Fin q) :
    ∃ z ∈ sample b a, ∀ x, c (z x) = c (tagged a id x) := by
  obtain ⟨u,v,m,e⟩ := same_edge (univ : Finset V) c (by rw [card_univ,n]; omega)
  have h := (edge_mem.mp m).2.2
  have direct (v : V) (ne : v ≠ a) (s : c v = c a) :
      ∃ z ∈ sample b a, ∀ x, c (z x) = c (tagged a id x) := by
    refine ⟨tagged v id,mem_union_left _ (mem_image_of_mem
      (fun t => tagged t id) (mem_erase.mpr ⟨ne,mem_univ _⟩)),?_⟩
    rintro (_|x)
    · exact s
    · rfl
  by_cases ua : u = a
  · subst u; exact direct _ h.ne.symm e.symm
  by_cases va : v = a
  · subst v; exact direct _ h.ne e
  have small : (u,v) ∈ edges (univ.erase a) :=
    edge_mem.mpr ⟨mem_erase.mpr ⟨ua,mem_univ _⟩,mem_erase.mpr ⟨va,mem_univ _⟩,h⟩
  have m' : (swap u v : V → V) ∈ exchanged (univ.erase a) := mem_image_of_mem _ small
  refine ⟨tagged a (swap u v),mem_union_right _ (mem_union_right _ (mem_image_of_mem _ m')),?_⟩
  rintro (_|x)
  · rfl
  · exact keep u v e x

theorem substitute (n : Fintype.card V = q+1) (a b : V) :
    Covers q (sample a b) (sample b a) := by
  intro c w hw
  by_cases m : w ∈ sample b a
  · exact ⟨w,m,fun _ => rfl⟩
  rcases mem_union.mp hw with t|r
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp t
    by_cases va : v = a
    · subst v; exact repair n a b c
    exact (m (mem_union_left _ (mem_image_of_mem (fun k => tagged k id)
      (mem_erase.mpr ⟨va,mem_univ _⟩)))).elim
  · exact (m (mem_union_right _ (by rw [union_comm]; exact r))).elim

theorem changes_size (n : Fintype.card V = q+1) (a : V) :
    2 * (changes a).card + q ≤ q*q := by
  have le : (changes a).card ≤ (edges (univ.erase a)).card :=
    card_image_le.trans card_image_le
  have h := edge_card (univ.erase a)
  rw [card_erase_of_mem (mem_univ a),card_univ,n,Nat.add_sub_cancel] at h
  omega

theorem sample_size (n : Fintype.card V = q+1) (a b : V) :
    (sample a b).card ≤ q*q := by
  have t := changes_size n a
  have z := changes_size n b
  have upper : (sample a b).card ≤ (univ.erase b).card + ((changes a).card + (changes b).card) :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le (card_union_le _ _))
  rw [card_erase_of_mem (mem_univ b),card_univ,n,Nat.add_sub_cancel] at upper
  omega

theorem sample_exact (hq : 3 ≤ q) (n : Fintype.card V = q+1) (d : a ≠ b) :
    (sample a b).card = q*q := by
  have p : Pair q (sample a b) (sample b a) := ⟨substitute n a b,substitute n b a⟩
  exact le_antisymm (sample_size n a b) (square (w:=tagged a id) (z:=tagged b id) hq p (combo d) (combo d.symm))

end

theorem square_sharp (hq : 3 ≤ q) :
    ∃ A B : Finset (Option (Fin (q+1)) → Fin (q+1)), Pair q A B ∧
      (A \ B).Nonempty ∧ (B \ A).Nonempty ∧ A.card = q*q ∧ B.card = q*q := by
  obtain ⟨a,b,d,_⟩ := collision (q:=q) (fun _ => ⟨0,by omega⟩)
  have n := Fintype.card_fin (q+1)
  exact ⟨sample a b,sample b a,⟨substitute n _ _,substitute n _ _⟩,
    ⟨tagged a id,combo d⟩,⟨tagged b id,combo d.symm⟩,sample_exact hq n d,sample_exact hq n d.symm⟩

end Partial
end Trays

#print axioms Trays.Partial.edge_mem
#print axioms Trays.Partial.edge_card
#print axioms Trays.Partial.same_edge
#print axioms Trays.Partial.exact_not_exchanged
#print axioms Trays.Partial.keep
#print axioms Trays.Partial.one_sharp
#print axioms Trays.Partial.here
#print axioms Trays.Partial.altered
#print axioms Trays.Partial.away
#print axioms Trays.Partial.combo
#print axioms Trays.Partial.repair
#print axioms Trays.Partial.substitute
#print axioms Trays.Partial.changes_size
#print axioms Trays.Partial.sample_size
#print axioms Trays.Partial.sample_exact
#print axioms Trays.Partial.square_sharp
