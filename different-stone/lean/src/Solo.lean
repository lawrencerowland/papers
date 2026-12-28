import Three
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- One specific response is missing. For each substitute choose a
   disagreement. Colouring the endpoints of every such pair differently
   rules them all out. The complete graph gives the threshold. -/
open Finset
open scoped Classical BigOperators
namespace Trays
namespace Partial
open Rigidity
variable {X V : Type*} {q : ℕ} {A B : Finset (X → V)} {w z : X → V}
  {x : X} {a b : V}

theorem recolour {Y : Type*} {E : Finset Y} {l r : Y → V}
    (ne : ∀ i ∈ E, l i ≠ r i) (a : V) (c : V → Fin q)
    (old : ∀ i ∈ E, l i ≠ a → r i ≠ a → c (l i) ≠ c (r i))
    (few : (E.filter fun i => l i = a ∨ r i = a).card < q) :
    ∃ d : V → Fin q, ∀ i ∈ E, d (l i) ≠ d (r i) := by
  let f := fun i => if l i = a then c (r i) else c (l i)
  let R := E.filter fun i => l i = a ∨ r i = a
  obtain ⟨k,_,hk⟩ := Finset.not_subset.mp (show ¬univ ⊆ R.image f from by
    intro sub
    have h := (card_le_card sub).trans card_image_le
    rw [card_univ,Fintype.card_fin] at h
    exact (not_le_of_gt few) h)
  let d := fun x => if x = a then k else c x
  refine ⟨d,?_⟩
  intro i hi eq
  by_cases h : l i = a
  · have j : r i ≠ a := fun e => ne i hi (h.trans e.symm)
    apply hk
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,Or.inl h⟩,by simpa [f,h,d,j] using eq.symm⟩
  by_cases j : r i = a
  · apply hk
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,Or.inr j⟩,by simpa [f,h,d,j] using eq⟩
  exact old i hi h j (by simpa [d,h,j] using eq)

/-- With fewer than q(q+1)/2 comparison edges a q-colouring can
    separate the ends of every edge. Edges may repeat. -/
theorem sparse {Y : Type*} (E : Finset Y) (l r : Y → V)
    (ne : ∀ i ∈ E, l i ≠ r i) (pos : 0 < q) (n : 2 * E.card < q * (q+1)) :
    ∃ c : V → Fin q, ∀ i ∈ E, c (l i) ≠ c (r i) := by
  induction q generalizing E with
  | zero => omega
  | succ q down =>
    induction E using Finset.strongInductionOn with
    | _ E ih =>
      by_cases empty : E = ∅
      · subst E
        exact ⟨fun _ => 0,by simp⟩
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr empty
      let a := l i
      let P := fun j => l j = a ∨ r j = a
      let F := E.filter fun j => ¬P j
      have small : F ⊂ E := filter_ssubset.mpr ⟨i,hi,fun h => h (Or.inl rfl)⟩
      have clean : ∀ j ∈ F, l j ≠ r j := fun _ h => ne _ (mem_filter.mp h).1
      by_cases few : (E.filter P).card < q+1
      · obtain ⟨c,h⟩ := ih F small clean (lt_of_le_of_lt
          (Nat.mul_le_mul_left 2 (card_le_card small.1)) n)
        exact recolour ne a c (fun j hj u v =>
          h j (mem_filter.mpr ⟨hj,not_or.mpr ⟨u,v⟩⟩)) few
      have sum : (E.filter P).card + F.card = E.card := filter_card_add_filter_neg_card_eq_card P
      have lt : 2 * F.card < q * (q+1) := by
        rw [show (q+1)*(q+1+1) = q*(q+1)+2*(q+1) by ring] at n
        omega
      have p : 0 < q := by
        by_contra! k
        have : q = 0 := by omega
        simp [this] at lt
      obtain ⟨c,h⟩ := down F clean p lt
      refine ⟨extra a c,?_⟩
      intro j hj eq
      by_cases ll : l j = a
      · have rr : r j ≠ a := fun e => ne j hj (ll.trans e.symm)
        exact Fin.succ_ne_zero (c (r j)) (by simpa [extra,ll,rr] using eq.symm)
      by_cases rr : r j = a
      · exact Fin.succ_ne_zero (c (l j)) (by simpa [extra,ll,rr] using eq)
      exact h j (mem_filter.mpr ⟨hj,not_or.mpr ⟨ll,rr⟩⟩) (by simpa [extra,ll,rr] using eq)

theorem one_with_exclusions (pos : 0 < q) (a : V) (C : Finset V) (omit : a ∉ C)
    (no : w ∉ B)
    (h : ∀ c : V → Fin q, (∀ b ∈ C, c b ≠ c a) →
        ∃ z ∈ B, ∀ x, c (z x) = c (w x)) :
    q * (q+1) ≤ 2 * (B.card + C.card) := by
  by_contra! lt
  by_cases empty : B = ∅
  · have c : ∃ c : V → Fin q, ∀ b ∈ C, c b ≠ c a := by
      apply sparse C id (fun _ => a) (fun b hb e => omit ((show b=a from e) ▸ hb)) pos
      omega
    obtain ⟨c,m⟩ := c
    obtain ⟨z,hz,_⟩ := h c m
    simp [empty] at hz
  obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr empty
  have diff (z) (hz : z ∈ B) : ∃ x, z x ≠ w x :=
    Function.ne_iff.mp (show z ≠ w from fun e => no (e ▸ hz))
  let idx := fun z => if h : z ∈ B then Classical.choose (diff z h)
                        else Classical.choose (diff u hu)
  let l : (X → V) ⊕ V → V := Sum.elim (fun z => z (idx z)) id
  let r : (X → V) ⊕ V → V := Sum.elim (fun z => w (idx z)) (fun _ => a)
  have sep : ∀ i ∈ B.disjSum C, l i ≠ r i := by
    intro i hi
    rcases mem_disjSum.mp hi with ⟨z,hz,rfl⟩|⟨v,hv,rfl⟩
    · change z (idx z) ≠ w (idx z)
      simp only [idx,dif_pos hz]
      exact Classical.choose_spec (diff z hz)
    · exact fun e => omit ((show v = a from e) ▸ hv)
  obtain ⟨c,hc⟩ := sparse _ l r sep pos (by rw [card_disjSum]; exact lt)
  obtain ⟨z,hz,e⟩ := h c (fun v hv => hc (.inr v) (inr_mem_disjSum.mpr hv))
  exact hc (.inl z) (inl_mem_disjSum.mpr hz) (e (idx z))

theorem one (pos : 0 < q) (c : Covers q A B) (hw : w ∈ A) (no : w ∉ B) :
    q * (q+1) ≤ 2 * B.card := by
  obtain ⟨z,hz,_⟩ := c (fun _ => ⟨0,pos⟩) w hw
  obtain ⟨x,_⟩ := Function.ne_iff.mp (show z ≠ w from fun e => no (e ▸ hz))
  simpa using one_with_exclusions pos (w x) ∅ (not_mem_empty _) no (fun f _ => c f w hw)

end Partial
end Trays

#print axioms Trays.Partial.recolour
#print axioms Trays.Partial.sparse
#print axioms Trays.Partial.one_with_exclusions
#print axioms Trays.Partial.one
