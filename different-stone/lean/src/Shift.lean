import TwoBins

/- Sharp examples with nonnegative entries, even if the sum of all
   entries on every row is prescribed to be the same. -/
open Finset Trays.Partial
open scoped Classical BigOperators
namespace Bins
namespace Examples
variable {I : Type*} [LinearOrder I] [Fintype I] {q : ℕ} {a b x y : I}

def peg (a : I) (i : I) : ℤ := if i = a then 2 else 1

def step (a x y : I) (i : I) : ℤ :=
  peg a i + (if i = x then 1 else 0) - (if i = y then 1 else 0)

theorem changed (h : a ≠ b) : peg a ≠ peg b := by
  intro e
  have := congrFun e a
  simp [peg,h] at this

theorem not_peg (d : x ≠ y) (e : a ≠ y) (b : I) : step a x y ≠ peg b := by
  intro h
  have t := congrFun h y
  simp only [step,peg,if_neg e.symm,if_neg d.symm,if_true] at t
  split at t <;> omega

theorem observe (c : I → Fin q) (a : I) (j : Fin q) :
    totals c (peg a) j =
    (univ.filter (fun i => c i = j)).card + (if c a = j then 1 else 0) := by
  have e (i : I) : peg a i = 1 + if i = a then 1 else 0 := by
    by_cases h : i = a <;> simp [peg,h]
  simp [totals,e,sum_add_distrib]

theorem slide (c : I → Fin q) (a x y : I) (e : c x = c y) :
    totals c (step a x y) = totals c (peg a) := by
  funext j
  simp [step,totals,sum_sub_distrib,sum_add_distrib,e]

theorem genuine (a x y : I) :
    (∀ i, 0 ≤ step a x y i) ∧ (∑ i, step a x y i) = Fintype.card I + (1:ℤ) := by
  constructor
  · intro i
    unfold step peg
    split_ifs <;> omega
  · have e := congrFun (slide (fun _ : I => (0 : Fin 1)) a x y rfl) 0
    rw [observe] at e
    simpa [totals] using e

def others (a b : I) := (univ.erase a).erase b

theorem rem (a b x : I) : x ∈ others a b ↔ x ≠ a ∧ x ≠ b := by
  simp [others,and_comm]

def moves (E : Finset I) (a : I) :=
  (edges E).image (fun k => step a k.1 k.2)

def shared (a b : I) :=
  ((others a b).image peg ∪ (others a b).image (step a b)) ∪
  (moves (others a b) a ∪ moves (others a b) b)

def offer (a b : I) := insert (peg a) (shared a b)

theorem symmetric (a b : I) : shared a b = shared b a := by
  have m : others a b = others b a := erase_right_comm ..
  have e : step a b = step b a := by
    funext x i
    unfold step peg
    split_ifs <;> omega
  unfold shared
  rw [m,e,union_comm (moves _ a)]

theorem unique (d : a ≠ b) : peg a ∈ offer a b \ offer b a := by
  refine mem_sdiff.mpr ⟨mem_insert_self _ _,?_⟩
  rw [offer,symmetric b a,mem_insert]
  rintro (h|h)
  · exact changed d h
  rcases mem_union.mp h with l|r
  · rcases mem_union.mp l with h|h
    · obtain ⟨x,hx,e⟩ := mem_image.mp h
      exact changed ((rem ..).mp hx).1 e
    obtain ⟨x,hx,e⟩ := mem_image.mp h
    obtain ⟨m,n⟩ := (rem ..).mp hx
    exact not_peg n.symm m.symm _ e
  have away (t : I) (h : t = a ∨ t = b) (f : peg a ∈ moves (others a b) t) : False := by
    obtain ⟨⟨x,y⟩,l,e⟩ := mem_image.mp f
    obtain ⟨_,m,n⟩ := edge_mem.mp l
    obtain ⟨u,v⟩ := (rem ..).mp m
    exact not_peg n.ne (by rcases h with rfl|rfl; exact u.symm; exact v.symm) _ e
  exact (mem_union.mp r).elim (away a (.inl rfl)) (away b (.inr rfl))

theorem repair (n : Fintype.card I = q+1) (c : I → Fin q) :
    ∃ z ∈ offer b a, totals c z = totals c (peg a) := by
  have same (x : I) (e : c x = c a) (ne : x ≠ a) :
      ∃ z ∈ offer b a, totals c z = totals c (peg a) := by
    refine ⟨peg x,?_,funext fun j => by rw [observe,observe,e]⟩
    by_cases r : x = b
    · rw [r]
      exact mem_insert_self _ _
    rw [offer,symmetric b a]
    exact mem_insert_of_mem (mem_union_left _ (mem_union_left _
      (mem_image_of_mem peg ((rem ..).mpr ⟨ne,r⟩))))
  have away (x : I) (e : c x = c b) (m : x ∈ others a b) :
      ∃ z ∈ offer b a, totals c z = totals c (peg a) := by
    rw [offer,symmetric b a]
    exact ⟨step a b x,mem_insert_of_mem (mem_union_left _ (mem_union_right _
      (mem_image_of_mem _ m))),slide c _ _ _ e.symm⟩
  obtain ⟨x,y,m,e⟩ := same_edge univ c (by rw [card_univ,n]; omega)
  have xy := (edge_mem.mp m).2.2
  by_cases xa : x = a
  · exact same y (e.symm.trans (congrArg c xa)) (xa ▸ xy.ne.symm)
  by_cases ya : y = a
  · exact same x (e.trans (congrArg c ya)) (ya ▸ xy.ne)
  by_cases xb : x = b
  · exact away y (e.symm.trans (congrArg c xb)) ((rem ..).mpr ⟨ya,xb ▸ xy.ne.symm⟩)
  by_cases yb : y = b
  · exact away x (e.trans (congrArg c yb)) ((rem ..).mpr ⟨xa,yb ▸ xy.ne⟩)
  have p : (x,y) ∈ edges (others a b) :=
    edge_mem.mpr ⟨(rem ..).mpr ⟨xa,xb⟩,(rem ..).mpr ⟨ya,yb⟩,xy⟩
  rw [offer,symmetric b a]
  exact ⟨step a x y,mem_insert_of_mem (mem_union_right _ (mem_union_left _
    (mem_image_of_mem (fun k : I × I => step a k.1 k.2) p))),slide c _ _ _ e⟩

theorem seen (n : Fintype.card I = q+1) (a b : I) : Includes q (offer a b) (offer b a) := by
  intro w hw c
  rcases mem_insert.mp hw with rfl|h
  · exact repair n c
  exact ⟨w,mem_insert_of_mem (by rw [symmetric]; exact h),rfl⟩

theorem good (a b : I) (w : I → ℤ) (hw : w ∈ offer a b) :
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = Fintype.card I + (1:ℤ) := by
  have p (u : I) : step u u u = peg u := by
    funext i; simp [step]
  rcases mem_insert.mp hw with rfl|h
  · rw [←p a]
    exact genuine ..
  rcases mem_union.mp h with l|r
  · rcases mem_union.mp l with m|m
    · obtain ⟨u,_,rfl⟩ := mem_image.mp m
      rw [←p u]
      exact genuine ..
    obtain ⟨u,_,rfl⟩ := mem_image.mp m
    exact genuine ..
  rcases mem_union.mp r with m|m <;> obtain ⟨u,_,rfl⟩ := mem_image.mp m <;> exact genuine ..

theorem cost (pos : 0 < q) (n : Fintype.card I = q+2) (d : a ≠ b) :
    (offer a b).card = q*(q+1)+1 := by
  have p : Both (q+1) (offer a b) (offer b a) := ⟨seen n _ _,seen n _ _⟩
  have l := two_sides pos p (unique d) (unique d.symm)
  apply le_antisymm _ l
  let K := others a b
  have m : K.card = q := by
    have z := card_erase_add_one (show b ∈ univ.erase a from mem_erase.mpr ⟨d.symm,mem_univ _⟩)
    have y := card_erase_add_one (mem_univ a)
    change ((univ.erase a).erase b).card = q
    rw [card_univ,n] at y
    omega
  have k := edge_card K
  rw [m] at k
  have bound : (shared a b).card ≤ (K.card+K.card)+((edges K).card+(edges K).card) := by
    apply (card_union_le ..).trans
    exact Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))
      ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))
  rw [m] at bound
  have upper := card_insert_le (peg a) (shared a b)
  unfold offer
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem sharp (pos : 0 < q) :
    ∃ A B : Finset (Fin (q+2) → ℤ), Both (q+1) A B ∧
      (A \ B).Nonempty ∧ (B \ A).Nonempty ∧
      A.card = q*(q+1)+1 ∧ B.card = q*(q+1)+1 ∧
      ∀ w ∈ A ∪ B, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = (q:ℤ)+3 := by
  let a : Fin (q+2) := 0
  let b : Fin (q+2) := 1
  have d : a ≠ b := by simp [a,b]
  have n := Fintype.card_fin (q+2)
  refine ⟨offer a b,offer b a,⟨seen n a b,seen n b a⟩,⟨_,unique d⟩,⟨_,unique d.symm⟩,
    cost pos n d,cost pos n d.symm,?_⟩
  intro w hw
  have t := (mem_union.mp hw).elim (good a b w) (good b a w)
  rw [n] at t
  exact ⟨t.1,by omega⟩

end Examples
end Bins

#print axioms Bins.Examples.changed
#print axioms Bins.Examples.not_peg
#print axioms Bins.Examples.observe
#print axioms Bins.Examples.slide
#print axioms Bins.Examples.genuine
#print axioms Bins.Examples.rem
#print axioms Bins.Examples.symmetric
#print axioms Bins.Examples.unique
#print axioms Bins.Examples.repair
#print axioms Bins.Examples.seen
#print axioms Bins.Examples.good
#print axioms Bins.Examples.cost
#print axioms Bins.Examples.sharp
