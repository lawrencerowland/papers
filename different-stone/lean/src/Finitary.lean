import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Countable

/- Sign of an integer permutation of finite support, using sign_bij
   to make the choice of a finite bounding set immaterial. -/
open Finset Equiv Equiv.Perm
open scoped Classical
namespace Trays
namespace Labels

def Bound (p : Perm ℤ) (S : Finset ℤ) := ∀ x, p x ≠ x → x ∈ S

variable {p : Perm ℤ} {S T : Finset ℤ}

theorem Bound.member (h : Bound p S) (x : ℤ) : x ∈ S ↔ p x ∈ S := by
  by_cases e : p x = x
  · rw [e]
  exact iff_of_true (h x e) (h (p x) (fun v => e (p.injective v)))

def cut (p : Perm ℤ) (S : Finset ℤ) (h : Bound p S) : Perm ↥S :=
  p.subtypePerm h.member

theorem same_sign (h : Bound p S) (k : Bound p T) :
    sign (cut p S h) = sign (cut p T k) := by
  have mv (x : ↥S) (e : cut p S h x ≠ x) : p x ≠ x.val :=
    fun t => e (Subtype.ext t)
  refine sign_bij (fun x e => ⟨x.val,k _ (mv x e)⟩) ?_ ?_ ?_
  · intro x _ _
    rfl
  · intro x y _ _ e
    exact Subtype.ext (congrArg (fun t : ↥T => t.val) e)
  intro y v
  have ne : p y.val ≠ y.val := fun e => v (Subtype.ext e)
  exact ⟨⟨y.val,h _ ne⟩,fun a => ne (congrArg Subtype.val a),rfl⟩

theorem extension (h : Bound p S) : ofSubtype (cut p S h) = p :=
  ofSubtype_subtypePerm h.member h

def signAt (d : ℤ) : ℤˣ := if d%2 = 0 then 1 else -1

def fits (p : Perm ℤ) (d : ℤ) :=
  ∃ (S : Finset ℤ) (h : Bound p S), sign (cut p S h) = signAt d

theorem same_parity {d e : ℤ} (x : fits p d) (y : fits p e) :
    d%2 = e%2 := by
  obtain ⟨S,h,u⟩ := x
  obtain ⟨T,k,v⟩ := y
  have g := u.symm.trans ((same_sign h k).trans v)
  have eq := congrArg Units.val g
  unfold signAt at eq
  split_ifs at eq <;> simp at eq <;> omega

theorem same {d e : ℤ} (x : fits p d) (h : d%2 = e%2) : fits p e := by
  obtain ⟨S,b,v⟩ := x
  exact ⟨S,b,by rw [v,signAt,signAt,h]⟩

theorem odd_swap {a b d e : ℤ} (x : fits p d) (ne : a ≠ b) (odd : d%2 ≠ e%2) :
    fits (swap a b * p) e := by
  obtain ⟨A,k,h⟩ := x
  let S := insert a (insert b A)
  have ca : a ∈ S := by simp [S]
  have cb : b ∈ S := by simp [S]
  have hp : Bound p S := fun t nt => by simp [S,k t nt]
  have hs : Bound (swap a b) S := by
    intro t nt
    rcases (swap_apply_ne_self_iff.mp nt).2 with rfl|rfl
    · exact ca
    exact cb
  have hsp : Bound (swap a b * p) S := by
    intro t nt
    by_cases y : p t = t
    · apply hs
      simpa [Perm.mul_apply,y] using nt
    exact hp t y
  have u : cut (swap a b) S hs = swap (⟨a,ca⟩ : ↥S) ⟨b,cb⟩ := by
    apply Equiv.Perm.ext
    intro t
    apply Subtype.ext
    change swap a b t.val = _
    simp only [swap_apply_def,Subtype.ext_iff]
    split_ifs <;> rfl
  have m : cut (swap a b * p) S hsp = cut (swap a b) S hs * cut p S hp := rfl
  refine ⟨S,hsp,?_⟩
  rw [m,u,map_mul,sign_swap (by simpa [Subtype.ext_iff] using ne),same_sign hp k,h]
  have z : (d%2 = 0 ∧ e%2 ≠ 0) ∨ (d%2 ≠ 0 ∧ e%2 = 0) := by omega
  rcases z with ⟨d0,e0⟩|⟨d0,e0⟩ <;> simp [signAt,d0,e0]

abbrev Stone := { u : Perm ℤ × ℤ // fits u.1 u.2 }

def first : Stone := ⟨(1,0),∅,fun _ ne => (ne rfl).elim,by
  change sign (1 : Perm ↥(∅ : Finset ℤ)) = signAt 0
  simp [signAt]⟩

theorem countable_stones : Countable Stone := by
  let decode := fun u : (Σ S : Finset ℤ, Perm ↥S) × ℤ => (ofSubtype u.1.2,u.2)
  have sub : {u : Perm ℤ × ℤ | fits u.1 u.2} ⊆ Set.range decode := by
    rintro ⟨p,d⟩ ⟨S,h,_⟩
    exact ⟨(⟨S,cut p S h⟩,d),Prod.ext (extension h) rfl⟩
  exact Set.countable_coe_iff.mp ((Set.countable_range decode).mono sub)

end Labels
end Trays

#print axioms Trays.Labels.Bound.member
#print axioms Trays.Labels.same_sign
#print axioms Trays.Labels.extension
#print axioms Trays.Labels.same_parity
#print axioms Trays.Labels.same
#print axioms Trays.Labels.odd_swap
#print axioms Trays.Labels.countable_stones
