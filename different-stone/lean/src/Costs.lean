import Solo
/- Costs at a position of disagreement. Write q+1 for the number
   of marks. Each disputed value needs a large class of its own.
   Keeping it apart just from its rivals here gives a second bound. -/
open Finset
open scoped Classical BigOperators
namespace Trays
namespace Partial
open Rigidity
variable {X V : Type*} {q : ℕ} {A B : Finset (X → V)} {w z : X → V}
  {x : X} {a b : V}

structure Pair (q : ℕ) (A B : Finset (X → V)) : Prop where
  ab : Covers q A B
  ba : Covers q B A

theorem Pair.symm (p : Pair q A B) : Pair q B A := ⟨p.ba,p.ab⟩

theorem Pair.column (p : Pair (q+1) A B) (x : X) (a : V) :
    Pair q (rows A x a) (rows B x a) := by
  have one {U T : Finset (X → V)} (h : Covers (q+1) U T) :
      Covers q (rows U x a) (rows T x a) := by
    intro c w hw
    obtain ⟨m,e⟩ := mem_filter.mp hw
    obtain ⟨z,hz,eq⟩ := h (extra a c) w m
    obtain ⟨k,l⟩ := private_colour a c eq
    exact ⟨z,mem_filter.mpr ⟨hz,(at_place k x).mpr e⟩,l⟩
  exact ⟨one p.ab,one p.ba⟩

theorem Pair.same (p : Pair (q+1) A B) (pos : 0 < q) (x : X) :
    seen A x = seen B x := by
  have dir {U T : Finset (X → V)} (r : Pair (q+1) U T) : seen U x ⊆ seen T x := by
    intro a m
    obtain ⟨w,hw,e⟩ := mem_seen.mp m
    obtain ⟨z,hz⟩ := covers_nonempty pos
      (show (rows U x a).Nonempty from ⟨w,mem_filter.mpr ⟨hw,e⟩⟩) (r.column x a).ab
    exact mem_seen.mpr ⟨z,mem_filter.mp hz⟩
  exact le_antisymm (dir p) (dir p.symm)

def Disputed (A B : Finset (X → V)) (x : X) (a : V) :=
  (∃ w ∈ A \ B, w x = a) ∨ (∃ w ∈ B \ A, w x = a)

def Clash (A B : Finset (X → V)) (x : X) :=
  ∃ u ∈ A \ B, ∃ v ∈ B \ A, u x ≠ v x

theorem Disputed.symm (h : Disputed A B x a) : Disputed B A x a := Or.symm h

theorem Pair.other (p : Pair (q+1) A B) (pos : 0 < q)
    (h : Disputed A B x a) : a ∈ seen A x := by
  rcases h with ⟨w,m,rfl⟩|⟨w,m,rfl⟩
  · exact seen_mem (mem_sdiff.mp m).1 x
  rw [p.same pos x]
  exact seen_mem (mem_sdiff.mp m).1 x

theorem Pair.star (p : Pair (q+1) A B) (pos : 0 < q)
    (hw : w ∈ B \ A) (e : w x = a) :
    q*(q+1) ≤ 2 * (rows A x a).card ∧
    (q+1)*(q+2)+2 ≤ 2*(rows A x a).card + 2*(seen A x).card := by
  obtain ⟨wb,wa⟩ := mem_sdiff.mp hw
  have no : w ∉ rows A x a := fun h => wa (mem_filter.mp h).1
  refine ⟨one pos (p.column x a).ba (mem_filter.mpr ⟨wb,e⟩) no,?_⟩
  have m : a ∈ seen A x := p.other pos (.inr ⟨w,hw,e⟩)
  have lt := one_with_exclusions (q:=q+1) (by omega) a ((seen A x).erase a)
    (not_mem_erase _ _) no (by
      intro c col
      obtain ⟨z,hz,eq⟩ := p.ba c w wb
      have h : z x = a := by
        by_contra ne
        exact col _ (mem_erase.mpr ⟨ne,seen_mem hz x⟩) ((eq x).trans (congrArg c e))
      exact ⟨z,mem_filter.mpr ⟨hz,h⟩,eq⟩)
  rw [show q+1+1=q+2 by omega] at lt
  have := card_erase_add_one m
  omega

theorem Pair.cost (p : Pair (q+1) A B) (pos : 0 < q)
    (h : Disputed A B x a) :
    q*(q+1) ≤ 2 * (rows A x a).card ∧
    (q+1)*(q+2)+2 ≤ 2*(rows A x a).card + 2*(seen A x).card := by
  by_cases r : ∃ w ∈ B \ A, w x = a
  · obtain ⟨w,hw,e⟩ := r
    exact p.star pos hw e
  obtain ⟨w,hw,e⟩ := h.resolve_right r
  have t := p.symm.star pos hw e
  rw [←p.same pos] at t
  have le : (rows B x a).card ≤ (rows A x a).card := by
    apply card_le_card
    intro z hz
    obtain ⟨m,f⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨by_contradiction fun h => r ⟨z,mem_sdiff.mpr ⟨m,h⟩,f⟩,f⟩
  omega

theorem Pair.second (p : Pair (q+1) A B) (pos : 0 < q) (hw : w ∈ A \ B)
    (e : w x = a) (size : 2 * (rows A x a).card = q*(q+1)) :
    ∃ z ∈ B \ A, z x = a := by
  by_contra no
  have sub : rows B x a ⊆ rows A x a := by
    intro z hz
    obtain ⟨m,f⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨by_contradiction fun h => no ⟨z,mem_sdiff.mpr ⟨m,h⟩,f⟩,f⟩
  have small : (rows B x a).card < (rows A x a).card := by
    apply card_lt_card ((ssubset_iff_of_subset sub).mpr ?_)
    obtain ⟨wa,wb⟩ := mem_sdiff.mp hw
    exact ⟨w,mem_filter.mpr ⟨wa,e⟩,fun h => wb (mem_filter.mp h).1⟩
  have := (p.symm.star pos hw e).1
  omega

theorem rows_left (A : Finset (X → V)) (x : X) (ha : a ∈ seen A x)
    (hb : b ∈ seen A x) (ne : a ≠ b) :
    (rows A x a).card + (rows A x b).card + (seen A x).card ≤ A.card + 2 ∧
    ∀ d ∈ seen A x, d ≠ a → d ≠ b →
      (rows A x a).card + (rows A x b).card + (rows A x d).card +
        (seen A x).card ≤ A.card + 3 := by
  let T := seen A x
  let R := (T.erase a).erase b
  let k := fun c => (rows A x c).card
  have below (L : Finset V) (sub : L ⊆ T) : L.card ≤ ∑ c ∈ L, k c := by
    have l : ∑ _c ∈ L, 1 ≤ ∑ c ∈ L, k c := by
      apply sum_le_sum
      intro c m
      obtain ⟨w,hw,e⟩ := mem_seen.mp (sub m)
      exact card_pos.mpr ⟨w,mem_filter.mpr ⟨hw,e⟩⟩
    simpa using l
  have mb : b ∈ T.erase a := mem_erase.mpr ⟨ne.symm,hb⟩
  have t : ∑ c ∈ T, k c = A.card := rows_sum A x
  have z : ∑ c ∈ R, k c + k b + k a = A.card := by
    dsimp only [R]
    rw [sum_erase_add _ k mb,sum_erase_add _ k ha]
    exact t
  have c1 : (T.erase a).card + 1 = (seen A x).card := card_erase_add_one ha
  have c2 : R.card + 1 = (T.erase a).card := card_erase_add_one mb
  have sub : R ⊆ T := (erase_subset _ _).trans (erase_subset _ _)
  have x1 := below R sub
  constructor
  · change k a + k b + (seen A x).card ≤ _
    omega
  intro d hd a' b'
  have md : d ∈ R := mem_erase.mpr ⟨b',mem_erase.mpr ⟨a',hd⟩⟩
  have x2 := below (R.erase d) ((erase_subset _ _).trans sub)
  have z' := sum_erase_add R k md
  have c3 := card_erase_add_one md
  change k a + k b + k d + (seen A x).card ≤ _
  omega

theorem Pair.sums (p : Pair (q+1) A B) (pos : 0 < q)
    (ha : Disputed A B x a) (hb : Disputed A B x b) (ne : a ≠ b) :
    (q+1)*(q+1) ≤ A.card + 1 ∧
    (A.card < (q+1)*(q+1) →
      (seen A x).card = q+2 ∧
      2*(rows A x a).card = q*(q+1) ∧ 2*(rows A x b).card = q*(q+1) ∧
      (2 ≤ q → ∀ d, Disputed A B x d → d = a ∨ d = b)) := by
  obtain ⟨la,ra⟩ := p.cost pos ha
  obtain ⟨lb,rb⟩ := p.cost pos hb
  obtain ⟨bound,rest⟩ := rows_left A x (p.other pos ha) (p.other pos hb) ne
  have e1 : (q+1)*(q+1) = q*(q+1)+q+1 := by ring
  have e2 : (q+1)*(q+2) = q*(q+1)+2*(q+1) := by ring
  refine ⟨by omega,?_⟩
  intro short
  refine ⟨by omega,by omega,by omega,?_⟩
  intro large d hd
  by_contra! k
  have s := rest d (p.other pos hd) k.1 k.2
  have m := (p.cost pos hd).1
  have l : 6 ≤ q*(q+1) := by nlinarith
  omega

theorem Pair.rough (p : Pair (q+1) A B) (pos : 0 < q)
    (hw : w ∈ A \ B) (hz : z ∈ B \ A) : (q+1)*(q+1) ≤ A.card + 1 := by
  obtain ⟨x,d⟩ := Function.ne_iff.mp (show w ≠ z from fun e =>
    (mem_sdiff.mp hw).2 (e.symm ▸ (mem_sdiff.mp hz).1))
  exact (p.sums pos (.inl ⟨w,hw,rfl⟩ : Disputed A B x (w x)) (.inr ⟨z,hz,rfl⟩) d).1

end Partial
end Trays

#print axioms Trays.Partial.Pair.symm
#print axioms Trays.Partial.Pair.column
#print axioms Trays.Partial.Pair.same
#print axioms Trays.Partial.Disputed.symm
#print axioms Trays.Partial.Pair.other
#print axioms Trays.Partial.Pair.star
#print axioms Trays.Partial.Pair.cost
#print axioms Trays.Partial.Pair.second
#print axioms Trays.Partial.rows_left
#print axioms Trays.Partial.Pair.sums
#print axioms Trays.Partial.Pair.rough
