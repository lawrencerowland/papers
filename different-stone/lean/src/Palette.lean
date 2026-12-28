import Slices
/- Identifying two letters in the palette. Outside the palette the reader
   remains freely programmable. -/
open Finset
open scoped Classical BigOperators
namespace Trays
namespace Rigidity
variable {X V : Type*} {q : ℕ} {S F : Finset (X → V)} {D : Finset V}
  {a b : V} {I J : Set X} {x y : X} {w z : X → V}

theorem mate (hid : ¬Alone q S) (hw : w ∈ S) (c : V → Fin q) :
    ∃ z ∈ S, z ≠ w ∧ ∀ x, c (z x) = c (w x) := by
  by_contra! no
  exact hid ⟨w,hw,c,fun z m eq => by_contradiction fun ne => by
    obtain ⟨x,d⟩ := no z m ne
    exact d (eq x)⟩

theorem labelled (n : D.card = q) (b : ↥D) (f : V → ↥D) (h : a ∉ D) :
    ∃ c : V → Fin q, Set.InjOn c ↑D ∧ c a = c b ∧
      ∀ v, v ∉ D → v ≠ a → c v = c (f v) := by
  let e : ↥D ≃ Fin q := Fintype.equivFinOfCardEq (by simpa)
  let g : V → ↥D := fun v => if hv : v ∈ D then ⟨v,hv⟩ else if v=a then b else f v
  have fixed' (v : ↥D) : g v = v := by simp [g,v.property]
  refine ⟨e ∘ g,?_,?_,?_⟩
  · intro r hr t ht eq
    have m := e.injective eq
    have s : g r = (⟨r,hr⟩ : ↥D) := fixed' ⟨r,hr⟩
    have u : g t = (⟨t,ht⟩ : ↥D) := fixed' ⟨t,ht⟩
    exact congrArg Subtype.val (s.symm.trans (m.trans u))
  · simp [Function.comp_apply,g,h,b.property]
  · intro v hv ne
    simp only [Function.comp_apply,fixed',g,dif_neg hv,if_neg ne]
    simp [(f v).property]

theorem merged (n : D.card = q) (ha : a ∉ D) (hb : b ∈ D) :
    ∃ c : V → Fin q, Set.InjOn c ↑D ∧ c a = c b := by
  obtain ⟨c,u,g,_⟩ := labelled n ⟨b,hb⟩ (fun _ => ⟨b,hb⟩) ha
  exact ⟨c,u,g⟩

theorem exclusive (n : D.card = q) (hq : 2 ≤ q) (ha : a ∉ D) (hb : b ∈ D) :
    ∃ c : V → Fin q, Set.InjOn c ↑D ∧ c a = c b ∧
    ∀ v, c v = c b → v = a ∨ v = b := by
  obtain ⟨d,hd,ne⟩ := exists_mem_ne (show 1 < D.card by omega) b
  obtain ⟨c,u,g,r⟩ := labelled n ⟨b,hb⟩ (fun _ => ⟨d,hd⟩) ha
  refine ⟨c,u,g,?_⟩
  intro v eq
  by_cases e : v = a
  · exact .inl e
  by_cases h : v ∈ D
  · exact .inr (u h hb eq)
  exact False.elim (ne (u hd hb ((r v h e).symm.trans eq)))

theorem force_pair (n : D.card = q) (hq : 2 ≤ q) (ha : a ∉ D) (hb : b ∈ D)
    {r s : V} (h : ∀ c : V → Fin q, Set.InjOn c ↑D → c a = c b → c r = c s) :
    r = s ∨ (r = a ∧ s = b) ∨ (r = b ∧ s = a) := by
  by_cases e : r = s
  · exact .inl e
  obtain ⟨d,hd,ne⟩ := exists_mem_ne (show 1 < D.card by omega) b
  have f (u v : V) (uv : u ≠ v)
      (m : ∀ c : V → Fin q, Set.InjOn c ↑D → c a = c b → c u = c v) :
      u = a ∨ u = b := by
    by_cases ua : u = a
    · exact .inl ua
    obtain ⟨c,l,g,k⟩ := exclusive n hq ha hb
    by_cases va : v = a
    · exact k _ ((m c l g).trans (va ▸ g))
    by_cases hu : u ∈ D
    · by_cases hv : v ∈ D
      · exact False.elim (uv (l hu hv (m c l g)))
      obtain ⟨c,l,g,t⟩ := labelled n ⟨b,hb⟩ (fun _ => ⟨b,hb⟩) ha
      exact .inr (l hu hb ((m c l g).trans (t v hv va)))
    by_cases hv : v ∈ D
    · obtain ⟨j,hj,nj⟩ := exists_mem_ne (show 1 < D.card by omega) v
      obtain ⟨c,l,g,t⟩ := labelled n ⟨b,hb⟩ (fun _ => ⟨j,hj⟩) ha
      exact False.elim (nj (l hj hv ((t u hu ua).symm.trans (m c l g))))
    let val : V → ↥D := fun x => if x=u then ⟨b,hb⟩ else ⟨d,hd⟩
    obtain ⟨c,l,g,t⟩ := labelled n ⟨b,hb⟩ val ha
    have t' := (t v hv va).symm.trans ((m c l g).symm.trans (t u hu ua))
    exact False.elim (ne (l hd hb (by simpa [val,uv.symm] using t')))
  rcases f r s e h with p | p <;>
    rcases f s r (Ne.symm e) (fun c k m => (h c k m).symm) with t | t
  · exact (e (p.trans t.symm)).elim
  · exact .inr (.inl ⟨p,t⟩)
  · exact .inr (.inr ⟨p,t⟩)
  · exact (e (p.trans t.symm)).elim

theorem Uniform.distinct (u : Uniform F D) (hw : w ∈ F) (hz : z ∈ F)
    {c : V → Fin q} (hc : Set.InjOn c ↑D)
    (eq : ∀ x, c (z x) = c (w x)) : z = w := by
  funext x
  by_cases m : Moves F x
  · have k := u x m
    exact hc (show z x ∈ D by rw [←k]; exact seen_mem hz x)
      (show w x ∈ D by rw [←k]; exact seen_mem hw x) (eq x)
  · exact fixed m hz hw

theorem Uniform.val (u : Uniform S D) (m : Moves S x) (hw : w ∈ S) : w x ∈ D :=
  u x m ▸ seen_mem hw x

/-- If every moving experiment has the full palette, a near-match can
    only be the complete transposition on the moving experiments. -/
theorem unique_merge (t : Tight q S) (u : Uniform S D) (n : D.card = q+1)
    (hw : w ∈ S) (ha : a ∈ D) (hb : b ∈ D) (ne : a ≠ b) :
    ∃ c : V → Fin q, ∀ z ∈ S, z ≠ w → (∀ i, c (z i) = c (w i)) →
      ∀ x, Moves S x → z x = if w x = a then b else
        if w x = b then a else w x := by
  obtain ⟨c,inj,g⟩ := merged (show (D.erase a).card = q by
    rw [card_erase_of_mem ha,n]; omega) (not_mem_erase _ _) (mem_erase.mpr ⟨ne.symm,hb⟩)
  refine ⟨c,?_⟩
  intro z hz diff eq
  have unchanged (i : X) (va : z i ≠ a) (wa : w i ≠ a) : z i = w i := by
    by_cases mi : Moves S i
    · exact inj (mem_erase.mpr ⟨va,u.val mi hz⟩) (mem_erase.mpr ⟨wa,u.val mi hw⟩) (eq i)
    · exact fixed mi hz hw
  have changes_a : places a z ≠ places a w := by
    intro same
    apply diff
    funext i
    by_cases v : z i = a
    · exact v.trans ((at_place same i).mp v).symm
    exact unchanged i v (mt (at_place same i).mpr v)
  have pair (r s : V) (l : r ∈ D) (r0 : r ≠ a) (cc : c r = c s) (t0 : s = a ∨ s = b) :
      r = b := by
    apply inj (mem_erase.mpr ⟨r0,l⟩) (mem_erase.mpr ⟨ne.symm,hb⟩)
    rcases t0 with p|p
    · rw [cc,p,g]
    · rw [cc,p]
  have changes_b : places b z ≠ places b w := by
    intro same
    apply changes_a
    ext i
    change z i = a ↔ w i = a
    by_cases mi : Moves S i
    · constructor
      · intro v
        by_contra h
        have k := pair _ _ (u.val mi hw) h (eq i).symm (.inl v)
        exact ne (v.symm.trans ((at_place same i).mpr k))
      · intro v
        by_contra h
        have k := pair _ _ (u.val mi hz) h (eq i) (.inl v)
        exact ne (v.symm.trans ((at_place same i).mp k))
    rw [fixed mi hz hw]
  intro i mi
  have neq (v : V) (h : places v z ≠ places v w) (zv : z i = v) (wv : w i = v) : False := by
    subst v
    exact h (at_width t (by rw [u i mi,n]) hz hw wv.symm)
  split
  · rename_i wa
    exact pair _ _ (u.val mi hz) (fun za => neq a changes_a za wa) (eq i) (.inl wa)
  · rename_i wa
    split
    · rename_i wb
      by_contra za
      exact neq b changes_b (pair _ _ (u.val mi hz) za (eq i) (.inr wb)) wb
    · rename_i wb
      exact unchanged i (fun za => wb (pair _ _ (u.val mi hw) wa (eq i).symm (.inl za))) wa

theorem swap_witness (t : Tight q S) (u : Uniform S D) (n : D.card = q+1)
    (hw : w ∈ S) (ha : a ∈ D) (hb : b ∈ D) (ne : a ≠ b) :
    ∃ z ∈ S, ∀ x, Moves S x → z x = if w x = a then b else
        if w x = b then a else w x := by
  obtain ⟨c,hc⟩ := unique_merge t u n hw ha hb ne
  obtain ⟨z,hz,diff,eq⟩ := mate t.hidden hw c
  exact ⟨z,hz,hc z hz diff eq⟩

theorem tight_blocks (t : Tight q S) (u : Uniform S D) (n : D.card = q+1) :
    Blocks S := by
  intro x y mx my w hw same z hz
  have hsize : (seen S x).card = q+1 := by rw [u x mx,n]
  have transport (r : X → V) (hr : r ∈ S) (e : r x = r y) (rx : r x = z x) :
      z x = z y :=
    rx.symm.trans ((at_place (at_width t hsize hr hz rx) y).mp e.symm).symm
  by_cases e : w x = z x
  · exact transport _ hw same e
  obtain ⟨r,hr,move⟩ := swap_witness t u n hw (u.val mx hw) (u.val mx hz) e
  apply transport r hr
  · simp [move x mx,move y my,same]
  · simp [move x mx]

end Rigidity
end Trays

#print axioms Trays.Rigidity.mate
#print axioms Trays.Rigidity.labelled
#print axioms Trays.Rigidity.merged
#print axioms Trays.Rigidity.exclusive
#print axioms Trays.Rigidity.force_pair
#print axioms Trays.Rigidity.Uniform.distinct
#print axioms Trays.Rigidity.Uniform.val
#print axioms Trays.Rigidity.unique_merge
#print axioms Trays.Rigidity.swap_witness
#print axioms Trays.Rigidity.tight_blocks
