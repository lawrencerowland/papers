import Legs

/- Equality in the no-isolation bound forces all moving experiments to
   display the same q+1 letters. Experiments that ever agree in their
   moving part always agree. Every transposition is realised. -/
open Finset
open scoped Classical BigOperators
namespace Trays
namespace Rigidity
variable {X V : Type*} {q : ℕ} {S F : Finset (X → V)} {D : Finset V}
  {a b : V} {I J : Set X} {x y : X} {w z : X → V}

section
variable (s : Split q S F a I)

theorem Split.rest (hz : z ∈ S) :
    z ∈ F ∨ ∃ j : Other S a I, z ∈ part a j.val S := by
  by_cases e : places a z = I
  · exact .inl (by rw [s.eq]; exact mem_filter.mpr ⟨hz,e⟩)
  exact .inr ⟨⟨places a z,mem_erase.mpr ⟨e,mem_image_of_mem _ hz⟩⟩,mem_filter.mpr ⟨hz,rfl⟩⟩

theorem Split.missing (k : Key q F a D) (hw : w ∈ F)
    {j : Other S a I} (hz : z ∈ part a j.val S) (l : Leg s j w z) :
    places (w (s.r j)) z ∉ patterns (w (s.r j)) F := by
  intro hm
  obtain ⟨u,hu,e⟩ := mem_image.mp hm
  obtain ⟨i,m⟩ := s.onto k hu (s.label k hw j)
  have eq := (at_place e (s.r i)).mp m
  by_cases same : i = j
  · subst i
    exact s.off hw j (eq.symm.trans (s.at_gain hz))
  exact same (s.unique k hw ((l i same).symm.trans eq))

theorem Split.lost_pattern (uni : Uniform F D) (n : D.card = q)
    (hw : w ∈ F) (hb : b ∈ D) :
    ∃ z ∈ S, places b z ∉ patterns b F ∧ Coupled a b w z := by
  have k := s.key uni n
  obtain ⟨j,rfl⟩ := s.onto k hw hb
  obtain ⟨z,hz,l⟩ := s.legs uni n hw j
  exact ⟨z,(mem_filter.mp hz).1,s.missing k hw hz l,s.coupling uni n hw hz l⟩

theorem Split.some_a (uni : Uniform F D) (n : D.card = q) (m : Moves F x) :
    a ∈ seen S x := by
  by_contra none
  have no (z) (hz : z ∈ S) : z x ≠ a := fun eq => none (mem_seen.mpr ⟨z,hz,eq⟩)
  obtain ⟨w,hw,v,hv,ne⟩ := m
  have va := no v (s.sub hv).1
  have wa := no w (s.sub hw).1
  have m : Moves F x := ⟨w,hw,v,hv,ne⟩
  have d := uni.val m hw
  obtain ⟨z,hz,newz,cw⟩ := s.lost_pattern uni n hw d
  obtain ⟨u,hu,newu,cv⟩ := s.lost_pattern uni n hv d
  have same := s.last (change_at m (seen_mem hw x)) hz hu newz newu
  have e : z x = w x := (cw x).resolve_right (by
    rintro (⟨h,_⟩|⟨_,h⟩)
    · exact no z hz h
    · exact wa h)
  have f := (at_place same x).mp e
  rcases cv x with p | ⟨p,_⟩ | ⟨_,p⟩
  · exact ne (f.symm.trans p)
  · exact no u hu p
  · exact va p

theorem Split.raised (uni : Uniform F D) (n : D.card = q) (m : Moves F x) :
    seen S x = insert a D := by
  symm
  apply eq_of_subset_of_card_le
  · apply insert_subset (s.some_a uni n m)
    rw [←uni x m]
    exact image_subset_image (show F ⊆ S from fun _ h => (s.sub h).1)
  rw [card_insert_of_not_mem (s.key uni n).out,n]
  exact width s.t _

theorem Split.pinned (uni : Uniform F D) (n : D.card = q) (fix : ¬Moves F x)
    (hw : w ∈ F) (ne : w x ≠ a) (hz : z ∈ S) : z x = w x := by
  rcases s.rest hz with h | ⟨j,hj⟩
  · exact fixed fix h hw
  obtain ⟨u,hu,l⟩ := s.back uni n hj
  have d : u x = w x := fixed fix hu hw
  have e : z x ≠ a := by
    intro za
    have all (p) (hp : p ∈ F) : p (s.r j) = w x := by
      obtain ⟨v,hv,r⟩ := s.legs uni n hp j
      have va : v x = a := (at_place
        ((mem_filter.mp hj).2.trans (mem_filter.mp hv).2.symm) x).mp za
      have d' := fixed fix hp hw
      rcases s.coupling uni n hp hv r x with eq | ⟨_,eq⟩ | ⟨_,eq⟩
      · exact (ne (d'.symm.trans (eq.symm.trans va))).elim
      · exact eq.symm.trans d'
      · exact (ne (d'.symm.trans eq)).elim
    obtain ⟨p,hp,r,hr,diff⟩ := s.moving uni n j
    exact diff ((all p hp).trans (all r hr).symm)
  rcases s.coupling uni n hu hj l x with eq|⟨eq,_⟩|⟨_,eq⟩
  · exact eq.trans d
  · exact (e eq).elim
  · exact (ne (d.symm.trans eq)).elim

theorem Split.newly_moving (uni : Uniform F D) (n : D.card = q) (m : Moves S x)
    (fix : ¬Moves F x) : seen S x = insert a D := by
  have now (w) (hw : w ∈ F) : w x = a := by
    by_contra ne
    obtain ⟨u,hu,v,hv,diff⟩ := m
    exact diff ((s.pinned uni n fix hw ne hu).trans (s.pinned uni n fix hw ne hv).symm)
  obtain ⟨w,hw⟩ := s.fine.ne
  obtain ⟨b,hb,ne⟩ := exists_mem_ne (moves_iff.mp m) a
  obtain ⟨z,hz,rfl⟩ := mem_seen.mp hb
  rcases s.rest hz with h | ⟨j,hj⟩
  · exact (ne (now z h)).elim
  symm
  apply eq_of_subset_of_card_le
  · apply insert_subset (mem_seen.mpr ⟨w,(s.sub hw).1,now w hw⟩)
    intro d hd
    obtain ⟨p,hp,rfl⟩ := mem_seen.mp (show d ∈ seen F (s.r j) by
      rw [uni _ (s.moving uni n j)]; exact hd)
    obtain ⟨v,hv,l⟩ := s.legs uni n hp j
    apply mem_seen.mpr
    refine ⟨v,(mem_filter.mp hv).1,?_⟩
    have va : v x ≠ a := mt (at_place
      ((mem_filter.mp hv).2.trans (mem_filter.mp hj).2.symm) x).mp ne
    rcases s.coupling uni n hp hv l x with eq|⟨eq,_⟩|⟨eq,_⟩
    · exact (va (eq.trans (now p hp))).elim
    · exact (va eq).elim
    · exact eq
  rw [card_insert_of_not_mem (s.key uni n).out,n]
  exact width s.t _

theorem Split.extend (uni : Uniform F D) (n : D.card = q) : Uniform S (insert a D) := by
  intro x m
  by_cases r : Moves F x
  · exact s.raised uni n r
  · exact s.newly_moving uni n m r

end

theorem uniformity (t : Tight q S) (hq : 2 ≤ q) :
    ∃ D : Finset V, D.card = q+1 ∧ Uniform S D := by
  induction q using Nat.strong_induction_on generalizing S with
  | h q ih =>
    obtain ⟨a,h⟩ := changes t.two
    obtain ⟨I,hi,low⟩ := exists_minimal (patterns a S) (t.ne.image _)
    let F := part a I S
    have s : Split q S F a I := ⟨t,hq,h,hi,low,rfl⟩
    have inside : ∃ D : Finset V, D.card = q ∧ Uniform F D := by
      by_cases e : q = 2
      · exact s.base e
      obtain ⟨D,n,u⟩ := ih (q-1) (by omega) s.fine (by omega)
      exact ⟨D,by omega,u⟩
    obtain ⟨D,n,u⟩ := inside
    exact ⟨insert a D,by rw [card_insert_of_not_mem (s.key u n).out,n],s.extend u n⟩

theorem classification (t : Tight q S) (hq : 2 ≤ q) :
    ∃ D : Finset V, D.card = q+1 ∧ Uniform S D ∧ Blocks S ∧
      ∀ w ∈ S, ∀ a ∈ D, ∀ b ∈ D, a ≠ b →
        ∃ z ∈ S, ∀ x, Moves S x → z x = if w x = a then b else
          if w x = b then a else w x := by
  obtain ⟨D,n,u⟩ := uniformity t hq
  exact ⟨D,n,u,tight_blocks t u n,fun _ hw _ ha _ hb ne => swap_witness t u n hw ha hb ne⟩

end Rigidity
end Trays

#print axioms Trays.Rigidity.Split.rest
#print axioms Trays.Rigidity.Split.missing
#print axioms Trays.Rigidity.Split.lost_pattern
#print axioms Trays.Rigidity.Split.some_a
#print axioms Trays.Rigidity.Split.raised
#print axioms Trays.Rigidity.Split.pinned
#print axioms Trays.Rigidity.Split.newly_moving
#print axioms Trays.Rigidity.Split.extend
#print axioms Trays.Rigidity.uniformity
#print axioms Trays.Rigidity.classification
