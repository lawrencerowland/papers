import Steps

/- Counting and weighted catalogues. Full observed histograms agree
   just when the signed differences sum to zero over each observed
   response. Once common mass is cancelled the positive and negative
   supports are disjoint. At equality all weights have one magnitude. -/
open Finset
open scoped Classical BigOperators
namespace Trays
namespace Tally
open Rigidity
variable {X V R : Type*} [LinearOrderedAddCommGroup R]
  {q : ℕ} {S : Finset (X → V)} {m : (X → V) → R} {w : X → V}

def Vanishes (q : ℕ) (S : Finset (X → V)) (m : (X → V) → R) :=
  ∀ c : V → Fin q, ∀ u : X → Fin q,
    ∑ z ∈ S.filter (fun z => c ∘ z = u), m z = 0

def positive (S : Finset (X → V)) (m : (X → V) → R) :=
  S.filter (fun z => 0 < m z)

def negative (S : Finset (X → V)) (m : (X → V) → R) :=
  S.filter (fun z => m z < 0)

noncomputable def live (S : Finset (X → V)) (m : (X → V) → R) :=
  S.filter (fun z => m z ≠ 0)

theorem difference {f g : (X → V) → R}
    (h : ∀ c : V → Fin q, ∀ u : X → Fin q,
      ∑ z ∈ S.filter (fun z => c ∘ z = u), f z =
      ∑ z ∈ S.filter (fun z => c ∘ z = u), g z) :
    Vanishes q S (fun w => f w - g w) := by
  intro c u
  rw [sum_sub_distrib,h c u,sub_self]

theorem trim (v : Vanishes q S m) : Vanishes q (live S m) m := by
  intro c u
  rw [←v c u]
  apply sum_subset
  · exact filter_subset_filter _ (filter_subset _ _)
  · intro z hz no
    by_contra ne
    obtain ⟨b,e⟩ := mem_filter.mp hz
    exact no (mem_filter.mpr ⟨mem_filter.mpr ⟨b,ne⟩,e⟩)

theorem strict (v : Vanishes q S m) :
    Covers q (live S m) (positive S m) ∧ Covers q (live S m) (negative S m) := by
  constructor
  · intro c w h
    obtain ⟨hw,nw⟩ := mem_filter.mp h
    by_contra! no
    have all : ∀ z ∈ S.filter (fun z => c ∘ z = c ∘ w), m z ≤ 0 := by
      intro z hz
      obtain ⟨b,e⟩ := mem_filter.mp hz
      by_contra! p
      obtain ⟨x,d⟩ := no z (mem_filter.mpr ⟨b,p⟩)
      exact d (congrFun e x)
    have wm : w ∈ S.filter (fun z => c ∘ z = c ∘ w) := mem_filter.mpr ⟨hw,rfl⟩
    have l := sum_neg' all ⟨w,wm,lt_of_le_of_ne (all w wm) nw⟩
    rw [v] at l
    exact lt_irrefl _ l
  · intro c w h
    obtain ⟨hw,nw⟩ := mem_filter.mp h
    by_contra! no
    have all : ∀ z ∈ S.filter (fun z => c ∘ z = c ∘ w), 0 ≤ m z := by
      intro z hz
      obtain ⟨b,e⟩ := mem_filter.mp hz
      by_contra! p
      obtain ⟨x,d⟩ := no z (mem_filter.mpr ⟨b,p⟩)
      exact d (congrFun e x)
    have wm : w ∈ S.filter (fun z => c ∘ z = c ∘ w) := mem_filter.mpr ⟨hw,rfl⟩
    have l := sum_pos' all ⟨w,wm,lt_of_le_of_ne (all w wm) (Ne.symm nw)⟩
    rw [v] at l
    exact lt_irrefl _ l

theorem no_single (v : Vanishes q S m) : ¬Alone q (live S m) := by
  rintro ⟨w,hw,c,e⟩
  have eq : (live S m).filter (fun z => c ∘ z = c ∘ w) = {w} := by
    ext z
    rw [mem_filter,mem_singleton]
    exact ⟨fun h => e _ h.1 (congrFun h.2),fun h => h.symm ▸ ⟨hw,rfl⟩⟩
  have key := trim v c (c ∘ w)
  rw [eq,sum_singleton] at key
  exact (mem_filter.mp hw).2 key

theorem signed (hq : 0 < q) (v : Vanishes q S m) (h : (live S m).Nonempty) :
    (q+1).factorial ≤ 2 * (positive S m).card ∧
    (q+1).factorial ≤ 2 * (negative S m).card :=
  ⟨cover_bound hq h (no_single v) (strict v).1,cover_bound hq h (no_single v) (strict v).2⟩

/-- It suffices for just one of the two nonnegative weighted catalogues
    to have small support. The rival is allowed any finite support. -/
theorem recovery (hq : 0 < q) {f g : (X → V) → R}
    (ng : ∀ w ∈ S, 0 ≤ g w)
    (size : 2 * (S.filter (fun w => 0 < f w)).card < (q+1).factorial)
    (h : ∀ c : V → Fin q, ∀ u : X → Fin q,
      ∑ z ∈ S.filter (fun z => c ∘ z = u), f z =
      ∑ z ∈ S.filter (fun z => c ∘ z = u), g z) :
    ∀ w ∈ S, f w = g w := by
  intro w hw
  by_contra ne
  have m : w ∈ live S (fun z => f z - g z) := mem_filter.mpr ⟨hw,sub_ne_zero.mpr ne⟩
  have key := (signed hq (difference h) ⟨w,m⟩).1
  have sub : positive S (fun z => f z - g z) ⊆ S.filter (fun z => 0 < f z) := by
    intro z hz
    obtain ⟨b,p⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨b,lt_of_le_of_lt (ng z b) (sub_pos.mp p)⟩
  exact not_le_of_gt size (key.trans (Nat.mul_le_mul_left 2 (card_le_card sub)))

theorem flips (v : Vanishes q S m) {D : Finset V} (p : Shape q (live S m) D)
    (hw : w ∈ live S m) {a b : V} (ha : a ∈ D) (hb : b ∈ D) (d : a ≠ b) :
    m (twist (live S m) a b w) = -m w := by
  obtain ⟨c,k⟩ := p.pair hw ha hb d
  obtain ⟨z,hz,ne,agreement⟩ := mate p.t.hidden hw c
  have both : (live S m).filter (fun z => c ∘ z = c ∘ w) = {z,w} := by
    ext u
    rw [mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨um,e⟩
      by_cases uw : u = w
      · exact .inr uw
      exact .inl ((k u um uw (congrFun e)).trans (k z hz ne agreement).symm)
    · rintro (rfl | rfl)
      · exact ⟨hz,funext agreement⟩
      · exact ⟨hw,rfl⟩
  have r := trim v c (c ∘ w)
  rw [both,sum_pair ne] at r
  rw [←k _ hz ne agreement]
  exact eq_neg_of_add_eq_zero_left r

theorem sharp_form (hq : 2 ≤ q) (v : Vanishes q S m) (hw : w ∈ live S m)
    (n : 2 * (positive S m).card = (q+1).factorial) :
    Tight q (live S m) ∧ ∀ z ∈ live S m, m z = m w ∨ m z = - m w := by
  have sub : positive S m ⊆ live S m := by
    intro z hz
    obtain ⟨u,r⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨u,ne_of_gt r⟩
  have t := minimum_cover hq ⟨w,hw⟩ sub (no_single v) (strict v).1 n
  obtain ⟨D,p⟩ := shaped t hq
  refine ⟨t,?_⟩
  intro z hz
  apply p.connected hw hz (fun r => m r = m w ∨ m r = -m w) (Or.inl rfl)
  intro r hr k a ha b hb d
  rw [flips v p hr ha hb d]
  rcases k with e|e
  · exact .inr (congrArg Neg.neg e)
  · exact .inl ((congrArg Neg.neg e).trans (neg_neg _))

end Tally
end Trays

#print axioms Trays.Tally.difference
#print axioms Trays.Tally.trim
#print axioms Trays.Tally.strict
#print axioms Trays.Tally.no_single
#print axioms Trays.Tally.signed
#print axioms Trays.Tally.recovery
#print axioms Trays.Tally.flips
#print axioms Trays.Tally.sharp_form
