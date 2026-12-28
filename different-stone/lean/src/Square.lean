import Costs

/- The exceptional step from two to three marks. If a three-row tray
   changes in both directions under two marks, then somewhere at least
   three different readings are used by rows in the symmetric difference.
   This rules out a putative pair of eight-row trays under three marks. -/
open Finset
open scoped Classical BigOperators
namespace Trays
namespace Partial
open Rigidity
variable {X V : Type*} {q : ℕ} {A B : Finset (X → V)} {w z : X → V}
  {x : X} {a b : V}

def Narrow (A B : Finset (X → V)) :=
  ∀ x a b, Disputed A B x a → Disputed A B x b → a ≠ b →
    ∀ d, Disputed A B x d → d = a ∨ d = b

theorem Pair.narrow (p : Pair (q+1) A B) (pos : 2 ≤ q) (short : A.card < (q+1)*(q+1)) :
    Narrow A B := by
  intro x a b h k d
  exact ((p.sums (by omega) h k d).2 short).2.2.2 pos

theorem row_extra {y : X} (m : w ∈ rows A y a \ rows B y a) : w ∈ A \ B := by
  obtain ⟨h,k⟩ := mem_sdiff.mp m
  obtain ⟨hw,e⟩ := mem_filter.mp h
  exact mem_sdiff.mpr ⟨hw,fun t => k (mem_filter.mpr ⟨t,e⟩)⟩

theorem Narrow.part (p : Narrow A B) (y : X) (a : V) :
    Narrow (rows A y a) (rows B y a) := by
  have up (x : X) (d : V) (h : Disputed (rows A y a) (rows B y a) x d) :
      Disputed A B x d := by
    rcases h with ⟨u,m,rfl⟩|⟨u,m,rfl⟩
    · exact Or.inl ⟨u,row_extra m,rfl⟩
    · exact Or.inr ⟨u,row_extra m,rfl⟩
  intro x c d h k ne v e
  exact p x c d (up _ _ h) (up _ _ k) ne v (up _ _ e)

theorem two_cuts {a b d e : V} (u : a ≠ b) (v : d ≠ e) :
    ∃ c : V → Fin 2, c a ≠ c b ∧ c d ≠ c e := by
  let l := fun i : Bool => if i then a else d
  let r := fun i : Bool => if i then b else e
  obtain ⟨c,hc⟩ := sparse univ l r (q:=2) (by
    intro i _
    cases i
    · exact v
    · exact u) (by decide) (by decide)
  exact ⟨c,hc true (mem_univ _),hc false (mem_univ _)⟩

theorem small_exchange (p : Pair 2 A B) (n : A.card = 3)
    (hw : w ∈ A \ B) {u v : X → V} {x y : X} (extras : B \ A = {u,v})
    (first : u x = w x) (second : v x ≠ w x) (diff : u y ≠ w y) : False := by
  obtain ⟨c,hx,hy⟩ := two_cuts second diff
  let read := fun t : X → V => c ∘ t
  have wu : read w ≠ read u := fun e => hy (congrFun e.symm y)
  have wv : read w ≠ read v := fun e => hx (congrFun e.symm x)
  have uv : read u ≠ read v := fun e => hx ((congrFun e.symm x).trans (congrArg c first))
  have all : ∀ t ∈ B, read t ∈ (A.erase w).image read := by
    intro t ht
    by_cases h : t ∈ A
    · have ne : t ≠ w := fun eq => (mem_sdiff.mp hw).2 (eq ▸ ht)
      exact mem_image_of_mem read (mem_erase.mpr ⟨ne,h⟩)
    have m : t ∈ B \ A := mem_sdiff.mpr ⟨ht,h⟩
    rw [extras,mem_insert,mem_singleton] at m
    obtain ⟨s,hs,e⟩ := p.ba c t ht
    have neq : s ≠ w := by
      intro f
      have r : read w = read t := f ▸ (show read s = read t from funext e)
      rcases m with rfl | rfl
      · exact wu r
      · exact wv r
    exact mem_image.mpr ⟨s,mem_erase.mpr ⟨neq,hs⟩,funext e⟩
  obtain ⟨z,hz,e⟩ := p.ab c w (mem_sdiff.mp hw).1
  have wm : read w ∈ (A.erase w).image read :=
    (show read z = read w from funext e) ▸ all _ hz
  have ub : u ∈ B := (mem_sdiff.mp (show u ∈ B \ A by rw [extras]; simp)).1
  have vb : v ∈ B := (mem_sdiff.mp (show v ∈ B \ A by rw [extras]; simp)).1
  have sub : ({read w,read u,read v} : Finset (X → Fin 2)) ⊆ (A.erase w).image read :=
    insert_subset wm (insert_subset (all _ ub) (singleton_subset_iff.mpr (all _ vb)))
  have l := (card_le_card sub).trans card_image_le
  rw [card_erase_of_mem (mem_sdiff.mp hw).1,n,
    card_eq_three.mpr ⟨_,_,_,wu,wv,uv,rfl⟩] at l
  omega

theorem binary_obstruction (p : Pair 2 A B) (n : A.card = 3)
    (hw : w ∈ A \ B) (hz : z ∈ B \ A) (nar : Narrow A B) : False := by
  let S := insert w (B \ A)
  have sub : S ⊆ A ∪ B :=
    insert_subset (mem_union_left _ (mem_sdiff.mp hw).1)
      ((sdiff_subset B A).trans (subset_union_right _ _))
  have all (i) (v) (m : v ∈ S) : Disputed A B i (v i) := by
    rcases mem_insert.mp m with rfl | out
    · exact Or.inl ⟨v,hw,rfl⟩
    · exact Or.inr ⟨v,out,rfl⟩
  have wide : Wide S A := by
    refine ⟨n,?_,?_⟩
    · intro c v hv
      rcases mem_union.mp (sub hv) with left|right
      · exact ⟨v,left,fun _ => rfl⟩
      exact p.ba c v right
    intro i m
    obtain ⟨u,hu,v,hv,ne⟩ := m
    have short : A.card < (1+1)*(1+1) := by omega
    exact ((p.sums (q:=1) (by decide) (all i u hu) (all i v hv) ne).2 short).1
  obtain ⟨i,e⟩ := Function.ne_iff.mp (show w ≠ z from fun eq =>
    (mem_sdiff.mp hw).2 (eq.symm ▸ (mem_sdiff.mp hz).1))
  have ws := (mem_sdiff.mp hw).1
  have sw : w ∈ S := mem_insert_self _ _
  have sz : z ∈ S := mem_insert_of_mem hz
  have m : Moves S i := ⟨w,sw,z,sz,e⟩
  obtain ⟨u,hb,same⟩ := p.ab (bit (· = w i)) w ws
  have hit : u i = w i := (same_bit.mp (same i)).mpr rfl
  have ua : u ∉ A := fun h => (mem_sdiff.mp hw).2 ((wide.solo m ws _ h hit) ▸ hb)
  have hu : u ∈ B \ A := mem_sdiff.mpr ⟨hb,ua⟩
  have us : u ∈ S := mem_insert_of_mem hu
  have extra : B \ A = {u,z} := by
    ext r
    rw [mem_insert,mem_singleton]
    constructor
    · intro hr
      have rs : r ∈ S := mem_insert_of_mem hr
      have key := wide.inj m
      have rr : r ∈ S \ A := mem_sdiff.mpr ⟨rs,(mem_sdiff.mp hr).2⟩
      rcases nar i _ _ (all i w sw) (all i z sz) e _ (all i r rs) with l | k
      · exact Or.inl (key rr (mem_sdiff.mpr ⟨us,ua⟩) (l.trans hit.symm))
      · exact Or.inr (key rr (mem_sdiff.mpr ⟨sz,(mem_sdiff.mp hz).2⟩) k)
    · rintro (rfl|rfl)
      · exact hu
      · exact hz
  obtain ⟨y,d⟩ := Function.ne_iff.mp (show u ≠ w from fun eq => ua (eq.symm ▸ ws))
  exact small_exchange p n hw extra hit (Ne.symm e) d

/-- With q≥3 marks, incomparable catalogues require at least q²
    distinct responses in each. No balancing of the sizes is assumed. -/
theorem square (hq : 3 ≤ q) (p : Pair q A B) (hw : w ∈ A \ B) (hz : z ∈ B \ A) :
    q*q ≤ A.card := by
  by_contra! short
  cases q with
  | zero => omega
  | succ q =>
    have pos : 0 < q := by omega
    obtain ⟨x,d⟩ := Function.ne_iff.mp (show w ≠ z from fun e =>
      (mem_sdiff.mp hw).2 (e.symm ▸ (mem_sdiff.mp hz).1))
    have k := (p.sums pos (.inl ⟨w,hw,rfl⟩ : Disputed A B x (w x))
      (.inr ⟨z,hz,rfl⟩) d).2 short
    have n := k.2.1
    obtain ⟨u,hu,h⟩ := p.second pos hw rfl n
    let R := rows A x (w x)
    let T := rows B x (w x)
    have g : Pair q R T := p.column x (w x)
    have left : w ∈ R \ T := mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hw).1,rfl⟩,
      fun f => (mem_sdiff.mp hw).2 (mem_filter.mp f).1⟩
    have right : u ∈ T \ R := mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hu).1,h⟩,
      fun f => (mem_sdiff.mp hu).2 (mem_filter.mp f).1⟩
    change 2 * R.card = q*(q+1) at n
    by_cases e : q = 2
    · subst q
      exact binary_obstruction g (by omega) left right ((p.narrow (by decide) short).part x (w x))
    cases q with
    | zero => omega
    | succ q =>
      have r := g.rough (by omega) left right
      have ge : 2 ≤ q := by omega
      nlinarith only [r,n,ge]

end Partial
end Trays

#print axioms Trays.Partial.Pair.narrow
#print axioms Trays.Partial.row_extra
#print axioms Trays.Partial.Narrow.part
#print axioms Trays.Partial.two_cuts
#print axioms Trays.Partial.small_exchange
#print axioms Trays.Partial.binary_obstruction
#print axioms Trays.Partial.square
