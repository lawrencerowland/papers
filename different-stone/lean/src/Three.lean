import Rigidity
/- Base case for rigidity when just one tray is known to have minimum
   size. At a varying experiment there are exactly three different
   readings on the three reference rows. A fourth row sharing a reading
   can disagree with its reference only by exchanging the other pair. -/
open Finset
open scoped Classical BigOperators
namespace Trays
namespace Rigidity
variable {X V : Type*} {q : ℕ} {S F : Finset (X → V)} {D : Finset V}
  {a b : V} {I J : Set X} {x y : X} {w z : X → V}

def Single (F : Finset (X → V)) (x : X) (w : X → V) : Prop :=
  ∀ v ∈ F, v x = w x → v = w

noncomputable def bit (P : V → Prop) (v : V) : Fin 2 := if P v then 1 else 0

theorem same_bit {p : V → Prop} : bit p a = bit p b ↔ (p a ↔ p b) := by
  by_cases ha : p a <;> by_cases hb : p b <;> simp [bit,ha,hb]

theorem sees (h : Covers 2 S F) (x : X) : seen S x ⊆ seen F x := by
  intro a ha
  obtain ⟨w,hw,rfl⟩ := mem_seen.mp ha
  obtain ⟨z,hz,e⟩ := h (bit (· = w x)) w hw
  exact mem_seen.mpr ⟨z,hz,(same_bit.mp (e x)).mpr rfl⟩

theorem hold (h : Covers 2 S F) (hz : z ∈ S)
    (hit : z x = w x) (sing : Single F x w) (P : V → Prop)
    (one : P (w x)) (other : ∀ v ∈ (seen F x).erase (w x), ¬P v) :
    ∀ y, P (w y) ↔ P (z y) := by
  obtain ⟨v,hv,e⟩ := h (bit P) z hz
  have eq : v x = w x := by
    by_contra ne
    exact other _ (mem_erase.mpr ⟨ne,seen_mem hv x⟩)
      ((same_bit.mp (e x)).mpr (by rw [hit]; exact one))
  rw [←sing _ hv eq]
  exact fun y => same_bit.mp (e y)

theorem disagreement (h : Covers 2 S F) (hz : z ∈ S)
    (hit : z x = w x) (sing : Single F x w) (d : w y ≠ z y) :
    w y ∈ (seen F x).erase (w x) ∧ z y ∈ (seen F x).erase (w x) := by
  have agree := hold h hz hit sing (· = w x) rfl (fun _ m => (mem_erase.mp m).1) y
  have left : w y ≠ w x := fun e => d (e.trans (agree.mp e).symm)
  have right : z y ≠ w x := fun e => d ((agree.mpr e).trans e.symm)
  constructor
  · by_contra outside
    have test := hold h hz hit sing (fun v => v = w x ∨ v = w y) (Or.inl rfl) (by
      rintro v m (e|rfl)
      · exact (mem_erase.mp m).1 e
      · exact outside m) y
    exact d ((test.mp (Or.inr rfl)).resolve_left right).symm
  · by_contra outside
    have test := hold h hz hit sing (fun v => v = w x ∨ v = z y) (Or.inl rfl) (by
      rintro v m (e|rfl)
      · exact (mem_erase.mp m).1 e
      · exact outside m) y
    exact d ((test.mpr (Or.inr rfl)).resolve_left left)

theorem three_single (n : F.card = 3) (m : Moves F x) : ∃ w ∈ F, Single F x w := by
  obtain ⟨u,v,z,_,_,_,rfl⟩ := card_eq_three.mp n
  by_cases e : v x = z x
  · have d : u x ≠ v x := by
      intro eq
      have k (w : X → V) (h : w ∈ ({u,v,z} : Finset (X → V))) : w x = z x := by
        simp only [mem_insert,mem_singleton] at h
        rcases h with rfl|rfl|rfl <;> first | rfl | exact e | exact eq.trans e
      obtain ⟨p,hp,r,hr,ne⟩ := m
      exact ne ((k _ hp).trans (k _ hr).symm)
    refine ⟨u,by simp,?_⟩
    intro t ht p
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · rfl
    · exact (d p.symm).elim
    · exact (d (p.symm.trans e.symm)).elim
  by_cases f : u x = v x
  · refine ⟨z,by simp,?_⟩
    intro t ht p
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact (e (f.symm.trans p)).elim
    · exact (e p).elim
    · rfl
  · refine ⟨v,by simp,?_⟩
    intro t ht p
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact (f p).elim
    · rfl
    · exact (e p.symm).elim

structure Three (S F : Finset (X → V)) : Prop where
  size : F.card = 3
  sub : F ⊆ S
  cover : Covers 2 S F
  hid : ¬Alone 2 S

theorem Three.wide (t : Three S F) (m : Moves S x) : (seen F x).card = 3 := by
  have v := moves_iff.mpr (lt_of_lt_of_le (moves_iff.mp m) (card_le_card (sees t.cover x)))
  obtain ⟨w,hw,sing⟩ := three_single t.size v
  obtain ⟨z,hz,ne,e⟩ := mate t.hid (t.sub hw) (bit (· = w x))
  have hit : z x = w x := (same_bit.mp (e x)).mpr rfl
  obtain ⟨y,d⟩ := Function.ne_iff.mp ne
  obtain ⟨l,r⟩ := disagreement t.cover hz hit sing (Ne.symm d)
  have lower := one_lt_card.mpr ⟨_,l,_,r,Ne.symm d⟩
  have eq := card_erase_add_one (seen_mem hw x)
  have upper : (seen F x).card ≤ 3 := card_image_le.trans t.size.le
  omega

structure Wide (S F : Finset (X → V)) : Prop where
  size : F.card = 3
  cover : Covers 2 S F
  wide : ∀ {x}, Moves S x → (seen F x).card = 3

theorem Wide.solo (t : Wide S F) (m : Moves S x) (hw : w ∈ F) : Single F x w := by
  have inj : Set.InjOn (fun z : X → V => z x) ↑F :=
    card_image_iff.mp ((t.wide m).trans t.size.symm)
  exact fun _ hz eq => inj hz hw eq

theorem Wide.pair (t : Wide S F) (m : Moves S x) (hw : w ∈ F) (hz : z ∈ S)
    (e : z x = w x) (ne : w y ≠ z y) :
    (seen F x).erase (w x) = {w y,z y} := by
  obtain ⟨l,r⟩ := disagreement t.cover hz e (t.solo m hw) ne
  symm
  refine eq_of_subset_of_card_le (insert_subset l (singleton_subset_iff.mpr r)) ?_
  rw [card_pair ne,card_erase_of_mem (seen_mem hw x),t.wide m]

theorem Wide.extra (t : Wide S F) (m : Moves S x) (hw : w ∈ F) (hz : z ∈ S)
    (out : z ∉ F) (e : z x = w x) (y : X) (v : Moves S y) :
    w y ≠ z y ↔ w y ∈ (seen F x).erase (w x) := by
  constructor
  · exact fun ne => (disagreement t.cover hz e (t.solo m hw) ne).1
  · intro mem eq
    obtain ⟨p,d⟩ := Function.ne_iff.mp (show w ≠ z from fun k => out (k ▸ hw))
    have py := t.pair v hw hz eq.symm d
    have px := t.pair m hw hz e d
    rw [px,←py] at mem
    exact (mem_erase.mp mem).1 rfl

theorem Wide.inj (t : Wide S F) (m : Moves S x) :
    Set.InjOn (fun z : X → V => z x) ↑(S \ F) := by
  intro u hu z hz e
  obtain ⟨us,uf⟩ := mem_sdiff.mp hu
  obtain ⟨zs,zf⟩ := mem_sdiff.mp hz
  obtain ⟨w,hw,ew⟩ := mem_seen.mp (sees t.cover x (seen_mem us x))
  have ez : z x = w x := (ew.trans e).symm
  funext y
  by_contra d
  have v : Moves S y := ⟨u,us,z,zs,d⟩
  have equiv := (t.extra m hw us uf ew.symm y v).trans (t.extra m hw zs zf ez y v).symm
  have left : w y ≠ u y := by
    intro e'
    exact d (e'.symm.trans (by_contradiction fun a => (equiv.mpr a) e'))
  have l := t.pair m hw us ew.symm left
  have r := t.pair m hw zs ez (equiv.mp left)
  have p : u y ∈ ({w y,z y} : Finset V) := by rw [←r,l]; simp
  exact d (mem_singleton.mp ((mem_insert.mp p).resolve_left left.symm))

theorem Three.small (t : Three S F) (hn : S.Nonempty) : S.card = 6 := by
  have low : 6 ≤ S.card := factorial_bound (show 0 < 2 by decide) hn t.hid
  obtain ⟨x,mx⟩ := diff_here (by omega : 1 < S.card)
  have sub : seen (S \ F) x ⊆ seen F x :=
    (image_subset_image (sdiff_subset S F : S \ F ⊆ S)).trans (sees t.cover x)
  have a : Wide S F := ⟨t.size,t.cover,fun m => t.wide m⟩
  have le : (S \ F).card ≤ 3 := by
    exact (card_image_of_injOn (a.inj mx)).symm.le.trans ((card_le_card sub).trans (t.wide mx).le)
  have e := card_sdiff_add_card_eq_card t.sub
  have := t.size
  omega

end Rigidity
end Trays

#print axioms Trays.Rigidity.same_bit
#print axioms Trays.Rigidity.sees
#print axioms Trays.Rigidity.hold
#print axioms Trays.Rigidity.disagreement
#print axioms Trays.Rigidity.three_single
#print axioms Trays.Rigidity.Three.wide
#print axioms Trays.Rigidity.Wide.solo
#print axioms Trays.Rigidity.Wide.pair
#print axioms Trays.Rigidity.Wide.extra
#print axioms Trays.Rigidity.Wide.inj
#print axioms Trays.Rigidity.Three.small
