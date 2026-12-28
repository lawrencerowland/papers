import Bins
import Attain

/- One missing vector with indistinguishable bin totals. Minimise the
   number of bins separating the vector from all its alternatives.
   Identifying any two occupied bins must then produce a match.
   A different pair needs a different alternative. -/
open Finset Trays.Partial
open scoped BigOperators Classical
namespace Bins
variable {I J : Type*} [Fintype I] {q : ℕ} {w z : I → ℤ} {A : Finset (I → ℤ)}

theorem all_bins [Fintype J] [DecidableEq J] (c : I → J) (w : I → ℤ) :
    ∑ j, totals c w j = ∑ i, w i := sum_fiberwise univ c w

theorem conserve [Fintype J] [DecidableEq J] {c : I → J} (e : totals c z = totals c w) :
    ∑ i, z i = ∑ i, w i := by
  rw [←all_bins c z,←all_bins c w,e]

theorem except_one [DecidableEq I] (i : I) (eq : ∑ j, z j = ∑ j, w j)
    (h : ∀ j, j ≠ i → z j = w j) : z = w := by
  have r : ∑ j ∈ univ.erase i, z j = ∑ j ∈ univ.erase i, w j :=
    sum_congr rfl (fun j hj => h _ (mem_erase.mp hj).1)
  funext j
  by_cases d : j = i
  · subst j
    rw [←sum_erase_add univ z (mem_univ i),←sum_erase_add univ w (mem_univ i),r] at eq
    exact add_left_cancel eq
  exact h _ d

theorem compress [DecidableEq J] (_pos : 0 < q) (c : I → J)
    (small : (univ.image c).card ≤ q)
    (cover : ∀ f : I → Fin q, ∃ z ∈ A, totals f z = totals f w) :
    ∃ z ∈ A, totals c z = totals c w := by
  let K := univ.image c
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥K ≤ Fintype.card (Fin q) by simpa [K] using small)
  let d := fun i => g ⟨c i,mem_image_of_mem c (mem_univ i)⟩
  obtain ⟨z,hz,m⟩ := cover d
  refine ⟨z,hz,funext (fun j => ?_)⟩
  by_cases h : j ∈ K
  · have r : univ.filter (fun i => c i = j) = univ.filter (fun i => d i = g ⟨j,h⟩) := by
      ext i
      simp [d,Subtype.ext_iff]
    unfold totals
    rw [r]
    exact congrFun m _
  · have r : univ.filter (fun i => c i = j) = ∅ := by
      ext i
      simp only [mem_filter,mem_univ,true_and,not_mem_empty,iff_false]
      exact fun e => h (e ▸ mem_image_of_mem c (mem_univ i))
    simp [totals,r]

section
variable [DecidableEq J] [Fintype J]
def join (c : I → J) (a b : J) (i : I) := if c i = b then a else c i

theorem fewer {c : I → J} {a b : J} (ha : a ∈ univ.image c) (hb : b ∈ univ.image c)
    (ne : a ≠ b) : (univ.image (join c a b)).card < (univ.image c).card := by
  apply lt_of_le_of_lt _ (card_erase_lt_of_mem hb)
  apply card_le_card
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  by_cases e : c i = b
  · simpa [join,e,ne] using ha
  · simp [join,e]

theorem join_out {c : I → J} {a b j : J} (u : j ≠ a) (v : j ≠ b) :
    totals (join c a b) w j = totals c w j := by
  have h : univ.filter (fun i => join c a b i = j) = univ.filter (fun i => c i = j) := by
    ext i
    by_cases d : c i = b <;> simp [join,d,u.symm,v.symm]
  rw [totals,totals,h]

theorem endpoints {c : I → J} {a b : J} (ne : totals c z ≠ totals c w)
    (e : totals (join c a b) z = totals (join c a b) w) :
    ∀ j, totals c z j ≠ totals c w j ↔ j = a ∨ j = b := by
  have eq : ∑ j, totals c z j = ∑ j, totals c w j := by rw [all_bins,all_bins,conserve e]
  have out (j) (u : j ≠ a) (v : j ≠ b) : totals c z j = totals c w j := by
    rw [←join_out u v,e,join_out u v]
  intro j
  constructor
  · intro d
    by_contra! o
    exact d (out _ o.1 o.2)
  rintro (l|l) k
  · subst j
    apply ne
    apply except_one b eq
    intro j d
    by_cases p : j = a
    · rw [p]; exact k
    exact out _ p d
  · subst j
    apply ne
    apply except_one a eq
    intro j d
    by_cases p : j = b
    · rw [p]; exact k
    exact out _ d p

end

section
variable [LinearOrder I]

theorem one_ordered (pos : 0 < q) (no : w ∉ A)
    (cover : ∀ f : I → Fin q, ∃ z ∈ A, totals f z = totals f w) :
    q * (q+1) ≤ 2 * A.card := by
  let T := univ.filter (fun c : I → I => ∀ z ∈ A, totals c z ≠ totals c w)
  have ne : T.Nonempty := by
    refine ⟨id,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro z hz eq
    have same : z = w := by
      funext i
      simpa [totals,sum_filter] using congrFun eq i
    exact no (same ▸ hz)
  obtain ⟨c,hc,best⟩ := exists_min_image T (fun c => (univ.image c).card) ne
  let K := univ.image c
  have large : q+1 ≤ K.card := by
    by_contra! s
    obtain ⟨z,hz,m⟩ := compress pos c (show K.card ≤ q by omega) cover
    exact (mem_filter.mp hc).2 _ hz m
  have hit (e : ↥(edges K)) : ∃ z ∈ A, totals (join c e.val.1 e.val.2) z =
        totals (join c e.val.1 e.val.2) w := by
    obtain ⟨a,b,d⟩ := edge_mem.mp e.property
    by_contra! bad
    exact not_le_of_gt (fewer a b d.ne) (best _ (mem_filter.mpr ⟨mem_univ _,bad⟩))
  choose f sub match' using hit
  have inj : Function.Injective (fun e => (⟨f e,sub e⟩ : ↥A)) := by
    intro e d h
    have same : f e = f d := congrArg Subtype.val h
    have m := match' e
    rw [same] at m
    have diff := (mem_filter.mp hc).2 _ (sub d)
    have u := endpoints diff m
    have v := endpoints diff (match' d)
    have h1 := (edge_mem.mp e.property).2.2
    have h2 := (edge_mem.mp d.property).2.2
    have l := (v e.val.1).mp ((u _).mpr (Or.inl rfl))
    have r := (v e.val.2).mp ((u _).mpr (Or.inr rfl))
    apply Subtype.ext
    apply Prod.ext
    · rcases l with g|g
      · exact g
      rcases r with j|j <;> simp_all only [g,j,lt_self_iff_false]; exact (lt_asymm h1 h2).elim
    · rcases r with j|j
      · rcases l with g|g <;> simp_all only [g,j,lt_self_iff_false]; exact (lt_asymm h1 h2).elim
      exact j
  have bound : (edges K).card ≤ A.card := by simpa using Fintype.card_le_of_injective _ inj
  have le := Nat.mul_le_mul (show q+1 ≤ K.card from large) (show q ≤ K.card - 1 by omega)
  have r : K.card * (K.card-1) = 2 * (edges K).card := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have := edge_card K
    omega
  rw [r,Nat.mul_comm (q+1)] at le
  omega

end

theorem alone (pos : 0 < q) (no : w ∉ A)
    (cover : ∀ f : I → Fin q, ∃ z ∈ A, totals f z = totals f w) :
    q * (q+1) ≤ 2 * A.card := by
  let e := Fintype.equivFin I
  letI : LinearOrder I := LinearOrder.lift' e e.injective
  exact one_ordered pos no cover

end Bins

#print axioms Bins.all_bins
#print axioms Bins.conserve
#print axioms Bins.except_one
#print axioms Bins.compress
#print axioms Bins.fewer
#print axioms Bins.join_out
#print axioms Bins.endpoints
#print axioms Bins.one_ordered
#print axioms Bins.alone
