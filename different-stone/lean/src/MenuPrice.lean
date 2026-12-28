import Instrument
import Weight

open Finset
open TheoremIV Bearer

/- The menu cost. The observable raw data at an address has arbitrary type A.
   A projection reads P chosen contacts from it. 'common' lists the additional
   worlds. Outside them a fixed wire always sees the same control, though that
   control's colour may vary. -/
namespace MenuCost
variable {D W A P I : Type} [Fintype P] [DecidableEq P]

def flat (s : P → Bool) := ∃ b, s = fun _ => b

theorem counting (u : W → P → Bool) (common : Finset W)
    (reach : ∀ s, ∃ w, u w = s)
    (uniform : ∀ w, w ∉ common → flat (u w)) :
    2 ^ Fintype.card P ≤ common.card + 2 := by
  classical
  let E : Finset (P → Bool) := {fun _ => true, fun _ => false}
  have Ebound : E.card ≤ 2 := by
    dsimp only [E]
    exact le_trans (card_insert_le ..) (by simp)
  have sub : univ ⊆ common.image u ∪ E := by
    intro s _
    obtain ⟨w,rfl⟩ := reach s
    by_cases hw : w ∈ common
    · exact mem_union_left _ (mem_image_of_mem u hw)
    · apply mem_union_right
      obtain ⟨b,eq⟩ := uniform w hw
      rw [eq]
      cases b <;> simp [E]
  calc
    _ = (univ : Finset (P → Bool)).card := by simp [Fintype.card_fun]
    _ ≤ _ := card_le_card sub
    _ ≤ (common.image u).card + E.card := card_union_le .. 
    _ ≤ _ := Nat.add_le_add card_image_le Ebound

theorem menuBound (q : D → W → A) (read : A → P → Bool) (common : Finset W)
    (wire : D → P → I) (colour : I → W → Bool)
    (fixed : ∀ x w, w ∉ common → ∀ p, read (q x w) p = colour (wire x p) w)
    (one : W) (outside : one ∉ common) (i : I)
    (single : ∀ j, colour j one = true → j = i)
    (x : D) (reach : ∀ s, ∃ w, read (q x w) = s)
    (M : Model D W) (access : ∀ v, M.R v one)
    (survives : ∀ v, Flag M (Powered q) x v) :
    2 ^ Fintype.card P ≤ common.card + 2 := by
  obtain ⟨v,allOn⟩ := reach (fun _ => true)
  obtain ⟨y,_,eq⟩ := (direct _ _ _ _).mp (survives v) one (access v)
  have now : q y one = q x v := congrArg Prod.snd eq
  have menu : Menu q y = Menu q x := congrArg Prod.fst eq
  have unique (p : P) : wire y p = i := by
    apply single
    rw [←fixed y one outside p,now,allOn]
  apply counting (fun w => read (q y w)) common
  · intro s
    obtain ⟨w,h⟩ := reach s
    have k : Menu q y (q x w) := by rw [menu]; exact ⟨w,rfl⟩
    obtain ⟨z,r⟩ := k
    exact ⟨z,(congrArg read r).trans h⟩
  · intro w hw
    refine ⟨colour i w,?_⟩
    funext p
    exact (fixed y w hw p).trans (congrArg (fun j => colour j w) (unique p))

end MenuCost

#print axioms MenuCost.counting
#print axioms MenuCost.menuBound
