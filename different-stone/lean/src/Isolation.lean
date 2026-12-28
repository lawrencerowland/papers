import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.PushNeg
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- All experiments may use one arbitrary, fixed q-colour reading of the output.
   The domains need not be finite. Only the catalogues are finite. -/
open Finset
open scoped Classical BigOperators

namespace Trays
variable {X V : Type*} {q : ℕ}

def places (a : V) (w : X → V) : Set X := {x | w x = a}

noncomputable def patterns (a : V) (S : Finset (X → V)) :=
  S.image (places a)

noncomputable def part (a : V) (I : Set X) (S : Finset (X → V)) :=
  S.filter fun w => places a w = I

def Alone (q : ℕ) (S : Finset (X → V)) :=
  ∃ (w : X → V), w ∈ S ∧ ∃ c : V → Fin q,
    ∀ z ∈ S, (∀ x, c (z x) = c (w x)) → z = w

def Covers (q : ℕ) (A B : Finset (X → V)) :=
  ∀ (c : V → Fin q), ∀ w ∈ A, ∃ z ∈ B, ∀ x, c (z x) = c (w x)

theorem part_ne {S : Finset (X → V)} {a : V} {I : Set X}
    (hi : I ∈ patterns a S) : (part a I S).Nonempty := by
  obtain ⟨w,hw,eq⟩ := mem_image.mp hi
  exact ⟨w,mem_filter.mpr ⟨hw,eq⟩⟩

theorem part_total (a : V) (S : Finset (X → V)) :
    ∑ I ∈ patterns a S, (part a I S).card = S.card := by
  exact (sum_card_fiberwise_eq_card_filter S (patterns a S) (places a)).trans
    (congrArg card (filter_true_of_mem (fun _ hw => mem_image_of_mem _ hw)))

theorem changes {S : Finset (X → V)} (h : 1 < S.card) :
    ∃ a, 1 < (patterns a S).card := by
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp h
  obtain ⟨x,hx⟩ := Function.ne_iff.mp uv
  refine ⟨u x,one_lt_card.mpr ⟨_,mem_image_of_mem _ hu,_,mem_image_of_mem _ hv,?_⟩⟩
  intro eq
  have m : x ∈ places (u x) v := eq ▸ (show x ∈ places (u x) u from rfl)
  exact hx (Eq.symm m)

theorem smaller {S : Finset (X → V)} {a : V}
    (h : 1 < (patterns a S).card) (I : Set X) :
    (part a I S).card < S.card := by
  obtain ⟨J,hj,ne⟩ := exists_mem_ne h I
  obtain ⟨w,hw,eq⟩ := mem_image.mp hj
  exact card_lt_card (filter_ssubset.mpr ⟨w,hw,eq.symm ▸ ne⟩)

/-- In a minimal occurrence class we can recolour a alone.
    At most one forbidden colour is needed for each other occurrence class. -/
theorem lift_alone {S : Finset (X → V)} {a : V} {I : Set X}
    (bound : (patterns a S).card ≤ q)
    (hi : I ∈ patterns a S) (low : ∀ J ∈ patterns a S, ¬J < I)
    (iso : Alone q (part a I S)) : Alone q S := by
  obtain ⟨w,hw,c,unique⟩ := iso
  obtain ⟨ws,wi⟩ := mem_filter.mp hw
  let R := (patterns a S).erase I
  have point : ∀ J ∈ R, ∃ x, x ∈ J ∧ x ∉ I := by
    intro J hj
    obtain ⟨ne,m⟩ := mem_erase.mp hj
    exact Set.not_subset.mp (fun sub => low J m (lt_of_le_of_ne sub ne))
  let D : Set X → Fin q := fun J =>
    if h : J ∈ R then c (w (Classical.choose (point J h))) else c a
  have spare : ¬(univ : Finset (Fin q)) ⊆ R.image D := by
    intro sub
    have h := (card_le_card sub).trans card_image_le
    rw [card_univ,Fintype.card_fin,card_erase_of_mem hi] at h
    have := card_pos.mpr (show (patterns a S).Nonempty from ⟨I,hi⟩)
    omega
  obtain ⟨k,_,hk⟩ := Finset.not_subset.mp spare
  let d : V → Fin q := fun v => if v = a then k else c v
  refine ⟨w,ws,d,?_⟩
  intro z hz same
  have zi : places a z = I := by
    by_contra ne
    let J := places a z
    have hJ : J ∈ R := mem_erase.mpr ⟨ne,mem_image_of_mem _ hz⟩
    let x := Classical.choose (point J hJ)
    obtain ⟨zx,nx⟩ := Classical.choose_spec (point J hJ)
    have za : z x = a := zx
    have wa : w x ≠ a := by
      intro e
      apply nx
      exact (congrArg (fun K => x ∈ K) wi).mp e
    have clash : k = c (w x) := by simpa [d,za,wa] using same x
    apply hk
    exact mem_image.mpr ⟨J,hJ,by simp only [D,dif_pos hJ]; exact clash.symm⟩
  apply unique z (mem_filter.mpr ⟨hz,zi⟩)
  intro x
  have both : z x = a ↔ w x = a := by
    change x ∈ places a z ↔ x ∈ places a w
    rw [zi,wi]
  by_cases t : z x = a
  · rw [t,both.mp t]
  · simpa [d,t,mt both.mpr t] using same x

theorem isolation (hq : 0 < q) (S : Finset (X → V)) (hne : S.Nonempty)
    (bound : ∀ a, (patterns a S).card ≤ q) : Alone q S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases many : 1 < S.card
    · obtain ⟨a,ha⟩ := changes many
      obtain ⟨I,hi,low⟩ := exists_minimal (patterns a S) (hne.image _)
      apply lift_alone (bound a) hi low
      apply ih _ (ssubset_iff_of_subset (filter_subset _ S) |>.mpr ?_) (part_ne hi)
      · intro b
        exact le_trans (card_le_card (image_subset_image (filter_subset _ S))) (bound b)
      · obtain ⟨J,hj,ne⟩ := exists_mem_ne ha I
        obtain ⟨z,hz,eq⟩ := mem_image.mp hj
        exact ⟨z,hz,fun h => ne (eq.symm.trans (mem_filter.mp h).2)⟩
    · have pos := card_pos.mpr hne
      obtain ⟨w,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
      exact ⟨w,mem_singleton_self w,fun _ => ⟨0,hq⟩,fun _ hz _ => mem_singleton.mp hz⟩

theorem branching (hq : 0 < q) {S : Finset (X → V)}
    (hne : S.Nonempty) (h : ¬Alone q S) : ∃ a, q < (patterns a S).card := by
  by_contra! small
  exact h (isolation hq S hne small)


/-- Giving a a private colour enforces equality of its positions. -/
noncomputable def extra (a : V) (c : V → Fin q) (v : V) : Fin (q+1) :=
  if v = a then 0 else (c v).succ

theorem private_colour (a : V) (c : V → Fin q) {w z : X → V}
    (eq : ∀ x, extra a c (z x) = extra a c (w x)) :
    places a z = places a w ∧ ∀ x, c (z x) = c (w x) := by
  have iff (x : X) : z x = a ↔ w x = a := by
    have e := eq x
    constructor
    · intro hz
      by_contra hw
      exact Fin.succ_ne_zero (c (w x)) (by simpa [extra,hz,hw] using e.symm)
    · intro hw
      by_contra hz
      exact Fin.succ_ne_zero (c (z x)) (by simpa [extra,hz,hw] using e)
  refine ⟨Set.ext iff,?_⟩
  intro x
  by_cases hz : z x = a
  · rw [hz,(iff x).mp hz]
  · simpa [extra,hz,mt (iff x).mpr hz] using eq x

theorem part_hidden (a : V) (I : Set X) {S : Finset (X → V)}
    (hid : ¬Alone (q+1) S) : ¬Alone q (part a I S) := by
  rintro ⟨w,hw,c,one⟩
  obtain ⟨ws,wi⟩ := mem_filter.mp hw
  apply hid
  refine ⟨w,ws,extra a c,?_⟩
  intro z hz m
  obtain ⟨zi,eq⟩ := private_colour a c m
  exact one z (mem_filter.mpr ⟨hz,zi.trans wi⟩) eq

theorem covers_part (a : V) (I : Set X) {A B : Finset (X → V)}
    (h : Covers (q+1) A B) : Covers q (part a I A) (part a I B) := by
  intro c w hw
  obtain ⟨ws,wi⟩ := mem_filter.mp hw
  obtain ⟨z,hz,m⟩ := h (extra a c) w ws
  obtain ⟨zi,eq⟩ := private_colour a c m
  exact ⟨z,mem_filter.mpr ⟨hz,zi.trans wi⟩,eq⟩

theorem factorial_bound (hq : 0 < q) {S : Finset (X → V)}
    (hne : S.Nonempty) (hid : ¬Alone q S) : (q+1).factorial ≤ S.card := by
  induction q generalizing S with
  | zero => omega
  | succ q ih =>
    obtain ⟨a,ha⟩ := branching hq hne hid
    by_cases h : q = 0
    · subst q
      exact le_trans ha card_image_le
    calc
      _ = (q + 1 + 1) * (q+1).factorial := Nat.factorial_succ _
      _ ≤ (patterns a S).card * (q+1).factorial := Nat.mul_le_mul_right _ ha
      _ = ∑ _I ∈ patterns a S, (q+1).factorial := by simp
      _ ≤ ∑ I ∈ patterns a S, (part a I S).card := by
        exact sum_le_sum (fun I hi => ih (by omega) (part_ne hi) (part_hidden a I hid))
      _ = _ := part_total a S

theorem opposite {A B : Finset (X → V)} (d : Disjoint A B)
    (ab : Covers q A B) (ba : Covers q B A) : ¬Alone q (A ∪ B) := by
  rintro ⟨w,hw,c,one⟩
  rcases mem_union.mp hw with wa | wb
  · obtain ⟨z,hz,h⟩ := ab c w wa
    exact disjoint_left.mp d wa ((one z (mem_union_right _ hz) h) ▸ hz)
  · obtain ⟨z,hz,h⟩ := ba c w wb
    exact disjoint_left.mp d ((one z (mem_union_left _ hz) h) ▸ hz) wb

theorem covers_nonempty {A B : Finset (X → V)} (hq : 0 < q)
    (ha : A.Nonempty) (ab : Covers q A B) : B.Nonempty := by
  obtain ⟨w,hw⟩ := ha
  obtain ⟨z,hz,_⟩ := ab (fun _ => ⟨0,hq⟩) w hw
  exact ⟨z,hz⟩

/-- Every catalogue covering the observations of a family in which no word
    can be isolated has size at least (q+1)!/2. No inclusion is required. -/
theorem cover_bound (hq : 0 < q) {S A : Finset (X → V)} (hs : S.Nonempty)
    (hid : ¬Alone q S) (cover : Covers q S A) : (q+1).factorial ≤ 2 * A.card := by
  induction q generalizing S A with
  | zero => omega
  | succ q ih =>
    by_cases h : q = 0
    · subst q
      have e := card_pos.mpr (covers_nonempty hq hs cover)
      change 2 ≤ 2 * A.card
      omega
    have pos : 0 < q := by omega
    obtain ⟨a,hp⟩ := branching hq hs hid
    calc
      _ = (q+1+1) * (q+1).factorial := Nat.factorial_succ _
      _ ≤ (patterns a S).card * (q+1).factorial := Nat.mul_le_mul_right _ hp
      _ = ∑ _I ∈ patterns a S, (q+1).factorial := by simp
      _ ≤ ∑ I ∈ patterns a S, 2 * (part a I A).card := by
        exact sum_le_sum fun I hi => ih pos (part_ne hi) (part_hidden a I hid)
          (covers_part a I cover)
      _ = 2 * (A.filter fun w => places a w ∈ patterns a S).card := by
        have hsum : ∑ I ∈ patterns a S, (part a I A).card =
            (A.filter fun w => places a w ∈ patterns a S).card :=
          sum_card_fiberwise_eq_card_filter A (patterns a S) (places a)
        simp_rw [two_mul]
        rw [sum_add_distrib,hsum]
      _ ≤ _ := Nat.mul_le_mul_left _ (card_filter_le _ _)

/-- Lower bound for each of two disjoint catalogues. -/
theorem each_bound (hq : 0 < q) {A B : Finset (X → V)} (ha : A.Nonempty)
    (d : Disjoint A B) (ab : Covers q A B) (ba : Covers q B A) :
    (q+1).factorial ≤ 2 * A.card := by
  apply cover_bound hq (ha.mono (subset_union_left A B)) (opposite d ab ba)
  intro c w hw
  rcases mem_union.mp hw with m | m
  · exact ⟨w,m,fun _ => rfl⟩
  · exact ba c w m

/-- There can be arbitrarily many worlds and no pair needs to be disjoint.
    If each word is absent somewhere and all observation sets agree, then
    every nonempty world needs at least (q+1)!/2 distinct words. -/
theorem worlds_bound {I : Type*} (W : I → Finset (X → V)) (hq : 0 < q)
    (i : I) (hn : (W i).Nonempty) (same : ∀ j k, Covers q (W j) (W k))
    (absent : ∀ w ∈ W i, ∃ j, w ∉ W j) : (q+1).factorial ≤ 2 * (W i).card := by
  let miss (w : X → V) := if h : w ∈ W i then Classical.choose (absent w h) else i
  let R := insert i ((W i).image miss)
  let S := R.biUnion W
  have sub (j) (hj : j ∈ R) : W j ⊆ S := fun _ hw => mem_biUnion.mpr ⟨j,hj,hw⟩
  have here : i ∈ R := mem_insert_self _ _
  have covered (j) : Covers q S (W j) := by
    intro c z hz
    obtain ⟨k,_,m⟩ := mem_biUnion.mp hz
    exact same k j c z m
  apply cover_bound hq (hn.mono (sub i here)) _ (covered i)
  rintro ⟨w,hw,c,one⟩
  have all (j) (hj : j ∈ R) : w ∈ W j := by
    obtain ⟨z,m,eq⟩ := covered j c w hw
    exact (one z (sub j hj m) eq) ▸ m
  have hi := all i here
  have contradiction := all (miss w) (mem_insert_of_mem (mem_image_of_mem miss hi))
  simp only [miss,dif_pos hi] at contradiction
  exact Classical.choose_spec (absent w hi) contradiction

end Trays

#print axioms Trays.part_ne
#print axioms Trays.part_total
#print axioms Trays.changes
#print axioms Trays.smaller
#print axioms Trays.lift_alone
#print axioms Trays.isolation
#print axioms Trays.branching
#print axioms Trays.private_colour
#print axioms Trays.part_hidden
#print axioms Trays.covers_part
#print axioms Trays.factorial_bound
#print axioms Trays.opposite
#print axioms Trays.covers_nonempty
#print axioms Trays.cover_bound
#print axioms Trays.each_bound
#print axioms Trays.worlds_bound
