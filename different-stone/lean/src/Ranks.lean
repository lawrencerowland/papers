import Shift

/- For an unordered response record let the q+1 raw letters occur
   0,1,...,q times in some order. Match by exchanging two merged bins.
   Equality here is equality of entire histograms of the reported sums. -/
open Finset Trays Equiv Equiv.Perm
open scoped BigOperators Classical
namespace Bins
namespace Ranks
variable {q : ℕ}
abbrev Profile (q : ℕ) := Fin (q+1) → ℤ

def score (p : Turn q) (i : Fin (q+1)) : ℤ := (p.symm i).val

theorem inject : Function.Injective (score (q:=q)) := by
  intro p r h
  have e : p.symm = r.symm := by
    apply Perm.ext
    intro i
    have l : ((p.symm i).val : ℤ) = (r.symm i).val := congrFun h i
    exact Fin.ext (by omega)
  exact Equiv.symm_bijective.injective e

noncomputable def bag (q : ℕ) (s : ℤˣ) := (Trays.half q s).image score

theorem same_size (q : ℕ) (s : ℤˣ) : (bag q s).card = (tray q s).card := by
  rw [bag,tray,card_image_of_injective _ inject,card_image_of_injective _ row_injective]

theorem apart (q : ℕ) (s : ℤˣ) : Disjoint (bag q s) (bag q (-s)) := by
  apply disjoint_left.mpr
  intro w h k
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  obtain ⟨r,hr,e⟩ := mem_image.mp k
  obtain rfl := inject e
  exact opposite_sign s (((half_mem _ _).mp hp).symm.trans ((half_mem _ _).mp hr))

theorem exchange {c : Fin (q+1) → Fin q} {a b : Fin (q+1)}
    (e : c a = c b) (w : Profile q) : totals c (w ∘ swap a b) = totals c w := by
  funext j
  unfold totals
  apply sum_bij (fun i _ => swap a b i)
  · intro i h
    simpa only [mem_filter,swap_same e,mem_univ] using h
  · exact fun _ _ _ _ h => (swap a b).injective h
  · intro i h
    exact ⟨swap a b i,by simpa only [mem_filter,swap_same e,mem_univ] using h,by simp⟩
  · intro i _
    rfl

theorem move (s : ℤˣ) {a b : Fin (q+1)} (d : a ≠ b)
    {w : Profile q} (hw : w ∈ bag q s) :
    w ∘ swap a b ∈ bag q (-s) := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
  exact mem_image.mpr ⟨_,half_flip d s hp,by
    funext i
    change (((swap a b * p)⁻¹ i).val : ℤ) = (p⁻¹ (swap a b i)).val
    simp⟩

theorem observe (s : ℤˣ) : Includes q (bag q s) (bag q (-s)) := by
  intro w m c
  obtain ⟨a,b,d,e⟩ := collision c
  exact ⟨_,move s d m,exchange e w⟩

theorem counted (s : ℤˣ) (c : Fin (q+1) → Fin q) (u : Fin q → ℤ) :
    ((bag q s).filter fun w => totals c w = u).card =
    ((bag q (-s)).filter fun w => totals c w = u).card := by
  obtain ⟨a,b,h,e⟩ := collision c
  let f := fun w : Profile q => w ∘ swap a b
  have twice (w : Profile q) : f (f w) = w := by
    funext x
    simp [f]
  have maps (t : ℤˣ) (w : Profile q)
      (hw : w ∈ (bag q t).filter fun z => totals c z = u) :
      f w ∈ (bag q (-t)).filter fun z => totals c z = u := by
    obtain ⟨m,v⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨move t h m,(exchange e w).trans v⟩
  refine card_bij (fun w _ => f w) (maps s) ?_ ?_
  · intro w _ z _ eq
    exact (twice w).symm.trans ((congrArg f eq).trans (twice z))
  · intro w hw
    have m := maps (-s) w hw
    rw [neg_neg] at m
    exact ⟨f w,m,twice w⟩

theorem sharp (pos : 0 < q) :
    ∃ A B : Finset (Profile q), A.Nonempty ∧ Disjoint A B ∧ Both q A B ∧
      A.card = B.card ∧ 2 * A.card = (q+1).factorial ∧
      (∀ w ∈ A ∪ B, ∀ i, 0 ≤ w i) ∧
      ∀ c : Fin (q+1) → Fin q, ∀ u : Fin q → ℤ,
        (A.filter fun w => totals c w = u).card = (B.filter fun w => totals c w = u).card := by
  obtain ⟨e,v⟩ := balanced pos
  refine ⟨bag q 1,bag q (-1),?_,apart q 1,⟨observe 1,?_⟩,?_,?_,?_,counted 1⟩
  · exact ⟨_,mem_image_of_mem score ((half_mem (1 : Turn q) _).mpr sign_one)⟩
  · simpa only [neg_neg] using (observe (q:=q) (-1))
  · rwa [same_size,same_size]
  · rwa [same_size]
  · intro w hw i
    rcases mem_union.mp hw with m|m <;> obtain ⟨p,_,rfl⟩ := mem_image.mp m <;> simp [score]

theorem single_sharp (pos : 0 < q) :
    ∃ A : Finset (Profile q), ∃ w : Profile q, w ∉ A ∧ Includes q {w} A ∧
      2*A.card = q*(q+1) ∧ (∀ z ∈ insert w A, ∀ i, 0 ≤ z i) := by
  let E := Trays.Partial.edges (univ : Finset (Fin (q+1)))
  let w := fun i : Fin (q+1) => (i.val : ℤ)
  let A := E.image (fun e => w ∘ swap e.1 e.2)
  have out : w ∉ A := by
    intro h
    obtain ⟨⟨a,b⟩,m,r⟩ := mem_image.mp h
    have ne := (Trays.Partial.edge_mem.mp m).2.2.ne
    have t := congrFun r a
    simp [w] at t
    exact ne (Fin.ext t.symm)
  have inc : ∀ c : Fin (q+1) → Fin q, ∃ z ∈ A, totals c z = totals c w := by
    intro c
    obtain ⟨a,b,m,e⟩ := Trays.Partial.same_edge univ c (by simp)
    exact ⟨_,mem_image_of_mem (fun v : Fin (q+1) × Fin (q+1) => w ∘ swap v.1 v.2) m,exchange e w⟩
  refine ⟨A,w,out,?_,le_antisymm ?_ (alone pos out inc),?_⟩
  · intro z hz
    rw [mem_singleton] at hz
    exact hz.symm ▸ inc
  · have ub : A.card ≤ E.card := card_image_le
    have eq := Trays.Partial.edge_card (univ : Finset (Fin (q+1)))
    rw [card_univ,Fintype.card_fin, Nat.add_mul q 1,one_mul] at eq
    dsimp only [E] at ub
    omega
  · intro z hz i
    rcases mem_insert.mp hz with rfl | m
    · simp [w]
    obtain ⟨e,_,rfl⟩ := mem_image.mp m
    simp [w]

end Ranks
end Bins

#print axioms Bins.Ranks.inject
#print axioms Bins.Ranks.same_size
#print axioms Bins.Ranks.apart
#print axioms Bins.Ranks.exchange
#print axioms Bins.Ranks.move
#print axioms Bins.Ranks.observe
#print axioms Bins.Ranks.counted
#print axioms Bins.Ranks.sharp
#print axioms Bins.Ranks.single_sharp
