import Minimum
import Mathlib.GroupTheory.Perm.Basic

/- Counts at equality. Each visible slot has all q+1 possible labels.
   At most one slot can be absent, and every transposition exchanges
   membership and non-membership in a minimum catalogue. -/
open Equiv
open Finset
open scoped Classical BigOperators
namespace Trays
namespace Rigidity
variable {X V : Type*} {q : ℕ} {S F : Finset (X → V)} {D : Finset V}
  {a b : V} {I J : Set X} {x y : X} {w z : X → V}

structure Shape (q : ℕ) (S : Finset (X → V)) (D : Finset V) : Prop where
  t : Tight q S
  n : D.card = q+1
  u : Uniform S D
  blocks : Blocks S

theorem shaped (t : Tight q S) (hq : 2 ≤ q) : ∃ D : Finset V, Shape q S D := by
  obtain ⟨D,n,u⟩ := uniformity t hq
  exact ⟨D,t,n,u,tight_blocks t u n⟩

noncomputable def twist (S : Finset (X → V)) (a b : V) (w : X → V) (x : X) :=
  if Moves S x then swap a b (w x) else w x

theorem twist_twice (S : Finset (X → V)) (a b : V) (w : X → V) :
    twist S a b (twist S a b w) = w := by
  funext x
  by_cases m : Moves S x <;> simp [twist,m]

theorem twist_inj (S : Finset (X → V)) (a b : V) : Function.Injective (twist S a b) :=
  Function.LeftInverse.injective (twist_twice S a b)

theorem Shape.pair (p : Shape q S D) (hw : w ∈ S) (ha : a ∈ D) (hb : b ∈ D) (d : a ≠ b) :
    ∃ c : V → Fin q, ∀ z ∈ S, z ≠ w → (∀ x, c (z x) = c (w x)) → z = twist S a b w := by
  obtain ⟨c,k⟩ := unique_merge p.t p.u p.n hw ha hb d
  refine ⟨c,?_⟩
  intro z hz ne m
  funext x
  by_cases v : Moves S x
  · simp only [twist,if_pos v,swap_apply_def]
    exact k z hz ne m x v
  · simp only [twist,if_neg v]; exact fixed v hz hw

theorem Shape.partner (p : Shape q S D) (hw : w ∈ S) (ha : a ∈ D) (hb : b ∈ D)
    (d : a ≠ b) : twist S a b w ∈ S ∧ twist S a b w ≠ w := by
  obtain ⟨c,k⟩ := p.pair hw ha hb d
  obtain ⟨z,hz,ne,m⟩ := mate p.t.hidden hw c
  exact (k z hz ne m) ▸ (show z ∈ S ∧ z ≠ w from ⟨hz,ne⟩)

noncomputable def shows (S : Finset (X → V)) (D : Finset V) (w : X → V) :=
  D.filter fun a => ∃ x, Moves S x ∧ w x = a

theorem Shape.used (p : Shape q S D) (hw : w ∈ S) : q ≤ (shows S D w).card := by
  have almost : (D \ shows S D w).card ≤ 1 := by
    apply card_le_one.mpr
    intro a am b bm
    obtain ⟨ha,na⟩ := mem_sdiff.mp am
    obtain ⟨hb,nb⟩ := mem_sdiff.mp bm
    by_contra diff
    apply (p.partner hw ha hb diff).2
    funext x
    by_cases m : Moves S x
    · have a' : w x ≠ a := fun e => na (mem_filter.mpr ⟨ha,x,m,e⟩)
      have b' : w x ≠ b := fun e => nb (mem_filter.mpr ⟨hb,x,m,e⟩)
      simp [twist,m,swap_apply_of_ne_of_ne a' b']
    · simp [twist,m]
  have h := card_sdiff_add_card_eq_card (show shows S D w ⊆ D from filter_subset _ _)
  rw [p.n] at h
  omega

def Alternates (S F : Finset (X → V)) (D : Finset V) : Prop :=
  ∀ w ∈ S, ∀ a ∈ D, ∀ b ∈ D, a ≠ b → (twist S a b w ∈ F ↔ w ∉ F)

theorem Shape.flips (p : Shape q S D) (sub : F ⊆ S)
    (h : Covers q S F) (n : 2 * F.card = (q+1).factorial) :
    Alternates S F D := by
  intro w hw a ha b hb d
  have outside (z : X → V) (hz : z ∈ S) (no : z ∉ F) : twist S a b z ∈ F := by
    obtain ⟨c,k⟩ := p.pair hz ha hb d
    obtain ⟨r,m,e⟩ := h c z hz
    exact k r (sub m) (fun eq => no (eq ▸ m)) e ▸ m
  have cover : (S \ F).image (twist S a b) = F := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro r hr
      obtain ⟨z,hm,rfl⟩ := mem_image.mp hr
      obtain ⟨m,l⟩ := mem_sdiff.mp hm
      exact outside z m l
    · rw [card_image_of_injective _ (twist_inj S a b)]
      have k := card_sdiff_add_card_eq_card sub
      rw [p.t.size,←n] at k
      omega
  constructor
  · intro hit
    rw [←cover] at hit
    obtain ⟨z,hz,e⟩ := mem_image.mp hit
    have b' := twist_inj S a b e
    subst z
    exact (mem_sdiff.mp hz).2
  exact outside w hw

/-- Connectivity by transpositions, without assuming a group action on
    the original collection of words. -/
theorem Shape.connected (p : Shape q S D) (hw : w ∈ S) (hz : z ∈ S)
    (P : (X → V) → Prop) (init : P w)
    (step : ∀ u ∈ S, P u → ∀ a ∈ D, ∀ b ∈ D, a ≠ b → P (twist S a b u)) : P z := by
  let bad (u : X → V) := D.filter fun a => places a u ≠ places a z
  let R := S.filter P
  obtain ⟨u,hu,low⟩ := exists_min_image R (fun v => (bad v).card)
    (show R.Nonempty from ⟨w,mem_filter.mpr ⟨hw,init⟩⟩)
  obtain ⟨us,pu⟩ := mem_filter.mp hu
  by_cases eq : u = z
  · exact eq ▸ pu
  obtain ⟨x,d⟩ := Function.ne_iff.mp eq
  have m : Moves S x := ⟨u,us,z,hz,d⟩
  let a := u x
  let b := z x
  let v := twist S a b u
  have da : a ∈ D := p.u.val m us
  have db : b ∈ D := p.u.val m hz
  have here : v ∈ R := mem_filter.mpr ⟨(p.partner us da db d).1,step u us pu a da b db d⟩
  have fixb : places b v = places b z := by
    ext i
    change v i = b ↔ z i = b
    by_cases y : Moves S i
    · have op : v i = b ↔ u i = a := by
        simp only [v,twist,if_pos y,swap_apply_eq_iff,swap_apply_right]
      rw [op]
      exact ⟨fun e => p.blocks i x y m u us e z hz,fun e => p.blocks i x y m z hz e u us⟩
    · rw [fixed y (show v ∈ S from (mem_filter.mp here).1) hz]
  have ab : a ∈ bad u := mem_filter.mpr ⟨da,fun h => d ((at_place h x).mp rfl).symm⟩
  have bb : b ∈ bad u := mem_filter.mpr ⟨db,fun h => d ((at_place h x).mpr rfl)⟩
  have sub : bad v ⊆ bad u := by
    intro e he
    obtain ⟨ed,une⟩ := mem_filter.mp he
    by_cases ea : e = a
    · exact ea.symm ▸ ab
    by_cases eb : e = b
    · exact eb.symm ▸ bb
    have g : places e v = places e u := by
      ext i
      change v i = e ↔ u i = e
      by_cases y : Moves S i
      · simp only [v,twist,if_pos y,swap_apply_eq_iff,swap_apply_of_ne_of_ne ea eb]
      · simp [v,twist,y]
    exact mem_filter.mpr ⟨ed,fun k => une (g.trans k)⟩
  have strict := card_lt_card ((ssubset_iff_of_subset sub).mpr
    ⟨b,bb,fun h => (mem_filter.mp h).2 fixb⟩)
  exact (not_le_of_gt strict (low v here)).elim

theorem Shape.two_sides (p : Shape q S D) {G : Finset (X → V)}
    (f : Alternates S F D) (g : Alternates S G D) (hw : w ∈ S) (hz : z ∈ S) :
    (w ∈ F ↔ w ∈ G) ↔ (z ∈ F ↔ z ∈ G) := by
  have follow : ∀ x ∈ S, ∀ y ∈ S, (x ∈ F ↔ x ∈ G) → (y ∈ F ↔ y ∈ G) := by
    intro x hx y hy k
    apply p.connected hx hy (fun v => v ∈ F ↔ v ∈ G) k
    intro v hv e a ha b hb d
    exact (f v hv a ha b hb d).trans ((not_congr e).trans (g v hv a ha b hb d).symm)
  exact ⟨follow w hw z hz,follow z hz w hw⟩

end Rigidity
end Trays

#print axioms Trays.Rigidity.shaped
#print axioms Trays.Rigidity.twist_twice
#print axioms Trays.Rigidity.twist_inj
#print axioms Trays.Rigidity.Shape.pair
#print axioms Trays.Rigidity.Shape.partner
#print axioms Trays.Rigidity.Shape.used
#print axioms Trays.Rigidity.Shape.flips
#print axioms Trays.Rigidity.Shape.connected
#print axioms Trays.Rigidity.Shape.two_sides
