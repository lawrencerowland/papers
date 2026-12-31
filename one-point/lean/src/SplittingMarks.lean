import SmallExtension
/-! When both answers are forced as limits inside the old plan, every closed lift covering it must contain both new points. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open Chorus
variable {X : Type} [TopologicalSpace X] {T : X → X} {a x y : X} {f : X → Bool} {K : Set X}
variable {n : ℕ}
variable [CompactSpace X] [T2Space X]

def twoSides (K : Set X) (a : X) (f : X → Bool) :=
  a ∈ K ∧ ∀ b : Bool, a ∈ closure {z | z ∈ K ∧ z ≠ a ∧ f z = b}

def onlyNow (T : X → X) (K : Set X) (a : X) :=
  ∀ y ∈ K, ∀ i : ℕ, 0 < i → T^[i] y ≠ a

def above (K : Set X) (T : X → X) (f : X → Bool) (a : X) :=
  (forgetBit (T:=T) (f:=f) (a:=a)) ⁻¹' K

theorem lift_equal (c : Continuous T) (l : quietOff f a) (h : onlyNow T K a)
    {y z : Extension T f a} (w : y ∈ above K T f a) (u : forgetBit y = forgetBit z)
    (e : extraBits y 0 = extraBits z 0) : y = z := by
  refine Subtype.ext (Prod.ext u ?_)
  funext i
  cases i with
  | zero => exact e
  | succ i =>
    exact congrArg (fun p => extraBits p i) (away_positive c l (h _ w) u)

theorem lift_countable (c : Continuous T) (l : quietOff f a) (h : onlyNow T K a)
    (b : K.Countable) : (above K T f a).Countable := by
  let r := fun y : Extension T f a => (forgetBit y,extraBits y 0)
  have d : MapsTo r (above K T f a) (K ×ˢ univ) := fun _ u => ⟨u,mem_univ _⟩
  exact d.countable_of_injOn (fun _ u _ _ e =>
    lift_equal c l h u (congrArg (@Prod.fst X Bool) e) (congrArg (@Prod.snd X Bool) e)) (b.prod countable_univ)

theorem both_needed (c : Continuous T) (l : quietOff f a) (s : twoSides K a f)
    {J : Set (Extension T f a)} (d : IsClosed J) (b : forgetBit '' J = K) (u : Bool) :
    ∃ y ∈ J, forgetBit y = a ∧ extraBits y 0 = u := by
  let D := {z | z ∈ K ∧ z ≠ a ∧ f z = u}
  let R := J ∩ {y | extraBits y 0 = u}
  have h : IsClosed R :=
    d.inter (isClosed_eq ((continuous_apply 0).comp extraBits_cont) continuous_const)
  have w : D ⊆ forgetBit '' R := by
    rintro z ⟨v,g,m⟩
    rw [← b] at v
    obtain ⟨y,t,rfl⟩ := v
    exact ⟨_,⟨t,(readable_at (n:=0) c l y g).trans m⟩,rfl⟩
  obtain ⟨y,⟨e,g⟩,m⟩ := closure_minimal w (h.isCompact.image forgetBit_cont).isClosed (s.2 u)
  exact ⟨y,e,m,g⟩

theorem above_essential (c : Continuous T) (l : quietOff f a) (s : twoSides K a f)
    (h : onlyNow T K a) {J : Set (Extension T f a)} (d : IsClosed J)
    (b : forgetBit '' J = K) : above K T f a ⊆ J := by
  intro y v
  by_cases e : forgetBit y = a
  · obtain ⟨z,w,r,u⟩ := both_needed c l s d b (extraBits y 0)
    rwa [lift_equal c l h v (e.trans r.symm) u.symm]
  · have j : forgetBit y ∈ forgetBit '' J := b.symm ▸ (show forgetBit y ∈ K from v)
    obtain ⟨z,w,r⟩ := j
    have q := (readable_at (n:=0) c l y e).trans
      ((congrArg f r.symm).trans (readable_at (n:=0) c l z (r.symm ▸ e)).symm)
    rwa [lift_equal c l h v r.symm q]
end
end Lens

#print axioms Lens.lift_equal
#print axioms Lens.lift_countable
#print axioms Lens.both_needed
#print axioms Lens.above_essential
