import Three

/- One minimum tray suffices. Every other response function lies in
   the same rigid family, even if the trays overlap or use different
   numbers of responses. -/
open Finset
open scoped Classical BigOperators
namespace Trays
namespace Rigidity
variable {X V : Type*} {q : ℕ} {S F : Finset (X → V)} {D : Finset V}
  {a b : V} {I J : Set X} {x y : X} {w z : X → V}

theorem patterns_equal {q : ℕ} (pos : 0 < q) (h : Covers (q+1) S F)
    (sub : F ⊆ S) (a : V) : patterns a F = patterns a S := by
  refine le_antisymm (image_subset_image sub) ?_
  intro I m
  obtain ⟨z,hz⟩ := covers_nonempty pos (part_ne m) (covers_part a I h)
  exact mem_image.mpr ⟨z,mem_filter.mp hz⟩

theorem cost_equality {q : ℕ} (pos : 0 < q) (h : Covers (q+1) S F)
    (sub : F ⊆ S) (hide : ¬Alone (q+1) S)
    (n : 2 * F.card = (q+1+1).factorial)
    (count : q+1 < (patterns a S).card) (hi : I ∈ patterns a S) :
    2 * (part a I F).card = (q+1).factorial := by
  have low (J) (hj : J ∈ patterns a S) : (q+1).factorial ≤ 2 * (part a J F).card :=
    cover_bound pos (part_ne hj) (part_hidden a J hide) (covers_part a J h)
  apply le_antisymm _ (low _ hi)
  by_contra! gt
  have lt : ∑ _J ∈ patterns a S, (q+1).factorial <
      ∑ J ∈ patterns a S, 2 * (part a J F).card :=
    sum_lt_sum low ⟨I,hi,gt⟩
  have total : ∑ J ∈ patterns a S, 2 * (part a J F).card = 2 * F.card := by
    rw [←patterns_equal pos h sub]
    simp_rw [two_mul]
    rw [sum_add_distrib,part_total]
  rw [total,n,Nat.factorial_succ (q+1),sum_const_nat (m:=(q+1).factorial) (fun _ _ => rfl)] at lt
  exact not_le_of_gt lt (Nat.mul_le_mul_right _ count)

theorem minimum_cover (hq : 2 ≤ q) (hs : S.Nonempty) (sub : F ⊆ S)
    (hide : ¬Alone q S) (h : Covers q S F)
    (n : 2 * F.card = (q+1).factorial) : Tight q S := by
  induction q generalizing S F with
  | zero => omega
  | succ q ih =>
    have pos : 0 < q := by omega
    refine ⟨by omega,?_,hide⟩
    by_cases e : q = 1
    · subst q
      change 2 * F.card = 6 at n
      exact (show Three S F from ⟨by omega,sub,h,hide⟩).small hs
    obtain ⟨a,hp⟩ := branching (by omega : 0 < q+1) hs hide
    have cost (I) (hi : I ∈ patterns a S) := cost_equality pos h sub hide n hp hi
    have rows' (I) (hi : I ∈ patterns a S) :
        (part a I S).card = 2 * (part a I F).card := by
      have t := ih (by omega) (part_ne hi)
        (show part a I F ⊆ part a I S from filter_subset_filter _ sub)
        (part_hidden a I hide) (covers_part a I h) (cost I hi)
      exact t.size.trans (cost I hi).symm
    calc
      _ = ∑ I ∈ patterns a S, (part a I S).card := (part_total _ _).symm
      _ = ∑ I ∈ patterns a S, 2 * (part a I F).card := sum_congr rfl rows'
      _ = 2 * F.card := by
        rw [←patterns_equal pos h sub]
        simp_rw [two_mul]
        rw [sum_add_distrib,part_total]
      _ = _ := n

/-- The extremal structure is forced even if only one catalogue is
    known to have minimum size. -/
theorem one_tray (hq : 2 ≤ q) (hs : S.Nonempty) (sub : F ⊆ S)
    (hide : ¬Alone q S) (h : Covers q S F) (n : 2 * F.card = (q+1).factorial) :
    S.card = (q+1).factorial ∧
    ∃ D : Finset V, D.card = q+1 ∧ Uniform S D ∧ Blocks S ∧
      ∀ w ∈ S, ∀ a ∈ D, ∀ b ∈ D, a ≠ b →
        ∃ z ∈ S, ∀ x, Moves S x → z x = if w x = a then b else
          if w x = b then a else w x := by
  have t := minimum_cover hq hs sub hide h n
  exact ⟨t.size,classification t hq⟩

/-- Pick one world witnessing each missing raw word. The union of
    these finitely many trays already exhausts the entire family at
    equality, even when there are infinitely many other worlds. -/
theorem possible {W : Type*} (T : W → Finset (X → V)) (i : W) (hq : 2 ≤ q)
    (hn : (T i).Nonempty) (same : ∀ j k, Covers q (T j) (T k))
    (absent : ∀ w ∈ T i, ∃ j, w ∉ T j) (size : 2 * (T i).card = (q+1).factorial) :
    ∃ S, Tight q S ∧ (∀ w, w ∈ S ↔ ∃ j, w ∈ T j) ∧ ∀ j, Covers q S (T j) := by
  let miss (w : X → V) := if h : w ∈ T i then Classical.choose (absent w h) else i
  let R := insert i ((T i).image miss)
  let S := R.biUnion T
  have sub (j) (hj : j ∈ R) : T j ⊆ S := fun _ hw => mem_biUnion.mpr ⟨j,hj,hw⟩
  have here : i ∈ R := mem_insert_self _ _
  have small : T i ⊆ S := sub i here
  have covered (j) : Covers q S (T j) := by
    intro c z hz
    obtain ⟨k,_,m⟩ := mem_biUnion.mp hz
    exact same k j c z m
  have hidden (P : Finset (X → V)) (sp : S ⊆ P) (k : Covers q P (T i)) :
      ¬Alone q P := by
    rintro ⟨w,hw,c,one⟩
    obtain ⟨z,hz,e⟩ := k c w hw
    have wi : w ∈ T i := (one z (sp (small hz)) e) ▸ hz
    have hj : miss w ∈ R := mem_insert_of_mem (mem_image_of_mem miss wi)
    obtain ⟨r,m,eq⟩ := same i (miss w) c w wi
    have wm : w ∈ T (miss w) := (one r (sp (sub _ hj m)) eq) ▸ m
    simp only [miss,dif_pos wi] at wm
    exact Classical.choose_spec (absent w wi) wm
  have base := minimum_cover hq (hn.mono small) small (hidden S (Subset.refl _) (covered i))
    (covered i) size
  refine ⟨S,base,?_,covered⟩
  intro w
  constructor
  · intro hw
    obtain ⟨j,_,m⟩ := mem_biUnion.mp hw
    exact ⟨j,m⟩
  rintro ⟨j,hj⟩
  have bigger : S ⊆ S ∪ T j := subset_union_left _ _
  have k : Covers q (S ∪ T j) (T i) := by
    intro c z hz
    rcases mem_union.mp hz with l|r
    · exact covered i c z l
    exact same j i c z r
  have t := minimum_cover hq (base.ne.mono bigger) (small.trans bigger)
    (hidden _ bigger k) k size
  rw [eq_of_subset_of_card_le bigger (t.size.trans base.size.symm).le]
  exact mem_union_right _ hj

end Rigidity
end Trays

#print axioms Trays.Rigidity.patterns_equal
#print axioms Trays.Rigidity.cost_equality
#print axioms Trays.Rigidity.minimum_cover
#print axioms Trays.Rigidity.one_tray
#print axioms Trays.Rigidity.possible
