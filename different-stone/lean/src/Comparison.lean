import Button
import Mathlib.Data.Set.Countable

/- One symmetric yes/no comparison applied to all pairs of positions.
   A loop at zero and both orientations of the successive links mark a path.
   The comparator may be chosen for a proposed target word. -/
open TheoremIV Bearer
open scoped Classical
namespace Trays
namespace Comparison
open Instruments
variable {V X : Type}

def near (a b : ℕ) : Prop :=
  (a = 0 ∧ b = 0) ∨ a+1 = b ∨ b+1 = a

theorem symmetric (a b : ℕ) : near a b ↔ near b a := by
  unfold near; omega

def path (p : V → Option ℕ) (a b : V) : Prop :=
  ∃ i j, p a = some i ∧ p b = some j ∧ near i j

theorem sym (p : V → Option ℕ) : Symmetric (path p) := by
  rintro a b ⟨i,j,l,r,h⟩
  exact ⟨j,i,r,l,(symmetric ..).mp h⟩

theorem see {p : V → Option ℕ} {a b : V} {i j : ℕ}
    (aa : p a = some i) (bb : p b = some j) :
    path p a b ↔ near i j := by
  constructor
  · rintro ⟨u,v,s,t,h⟩
    have : i = u := Option.some.inj (aa.symm.trans s)
    have : j = v := Option.some.inj (bb.symm.trans t)
    subst u v; exact h
  exact fun h => ⟨i,j,aa,bb,h⟩

theorem read_rank {p : V → Option ℕ} {f g : X → V}
    (lower : ∀ x n, p (f x) = some n → ∀ k, k < n → ∃ y, p (f y) = some k)
    (eq : ∀ x y, path p (g x) (g y) ↔ path p (f x) (f y)) :
    ∀ n x, p (f x) = some n → p (g x) = some n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx
    cases n with
    | zero =>
      obtain ⟨a,b,h,k,e⟩ := (eq x x).mpr ((see hx hx).mpr (by unfold near; omega))
      have : a = b := Option.some.inj (h.symm.trans k)
      rw [show a = 0 by unfold near at e; omega] at h
      exact h
    | succ m =>
      obtain ⟨y,hy⟩ := lower x _ hx m (by omega)
      have gy := ih m (by omega) y hy
      obtain ⟨a,b,h,k,e⟩ := (eq y x).mpr ((see hy hx).mpr (by unfold near; omega))
      have : a = m := Option.some.inj (h.symm.trans gy)
      subst a
      suffices b = m+1 from this ▸ k
      by_contra bad
      unfold near at e
      by_cases z : b = 0
      · have h0 := (see hx hx).mp ((eq x x).mp ((see k k).mpr (by unfold near; omega)))
        unfold near at h0; omega
      obtain ⟨u,hu⟩ := lower x _ hx (b-1) (by omega)
      have gu := ih (b-1) (by omega) u hu
      have he := (see hu hx).mp ((eq u x).mp ((see gu k).mpr (by unfold near; omega)))
      unfold near at he
      omega

theorem ranks (A : Set V) (ct : A.Countable) :
    ∃ p : V → Option ℕ, (∀ x ∈ A, ∃ i, p x = some i) ∧
      (∀ x y i, p x = some i → p y = some i → x = y) ∧
      (∀ x n, p x = some n → ∀ k, k < n → ∃ y ∈ A, p y = some k) := by
  letI : Countable ↥A := Set.countable_coe_iff.mp ct
  have t : ∃ e : ↥A → ℕ, Function.Injective e ∧
      ∀ a k, k < e a → ∃ b, e b = k := by
    cases finite_or_infinite ↥A with
    | inl h =>
      letI := Fintype.ofFinite ↥A
      let u := Fintype.equivFin ↥A
      refine ⟨fun a => (u a).val,fun a b e => u.injective (Fin.ext e),?_⟩
      intro a k hk
      refine ⟨u.symm ⟨k,hk.trans (u a).isLt⟩,?_⟩
      simp
    | inr h =>
      obtain ⟨u⟩ := nonempty_equiv_of_countable (α:=↥A) (β:=ℕ)
      exact ⟨u,u.injective,fun _ k _ => u.surjective k⟩
  obtain ⟨e,inj,down⟩ := t
  let p := fun x => if h : x ∈ A then some (e ⟨x,h⟩) else none
  have inv (x i) (s : p x = some i) : ∃ y : ↥A, y.val = x ∧ e y = i := by
    by_cases h : x ∈ A
    · exact ⟨⟨x,h⟩,rfl,by simpa [p,h] using s⟩
    simp [p,h] at s
  refine ⟨p,fun x hx => ⟨e ⟨x,hx⟩,by simp [p,hx]⟩,?_,?_⟩
  · intro x y i h k
    obtain ⟨a,rfl,ha⟩ := inv x i h
    obtain ⟨b,rfl,hb⟩ := inv y i k
    exact congrArg Subtype.val (inj (ha.trans hb.symm))
  intro x n h k lt
  obtain ⟨a,_,rfl⟩ := inv x n h
  obtain ⟨y,rfl⟩ := down a k lt
  exact ⟨y.val,y.property,by simp [p,y.property]⟩

theorem isolates (f : X → V) (c : (Set.range f).Countable) :
    ∃ R : V → V → Prop, Symmetric R ∧
    ∀ g : X → V, (∀ x y, R (g x) (g y) ↔ R (f x) (f y)) → g = f := by
  obtain ⟨p,onto,inj,down⟩ := ranks _ c
  refine ⟨path p,sym p,?_⟩
  intro g eq
  have low (x n) (h : p (f x) = some n) (k) (lt : k < n) : ∃ y, p (f y) = some k := by
    obtain ⟨_,⟨y,rfl⟩,e⟩ := down (f x) _ h k lt
    exact ⟨y,e⟩
  funext x
  obtain ⟨n,h⟩ := onto (f x) ⟨x,rfl⟩
  exact inj _ _ _ (read_rank low eq n x h) h

variable {D W : Type}

def view (g : D → W → X → V) (R : V → V → Prop) (j : D) (v : W) (u : X × X) :=
  R (g j v u.1) (g j v u.2)

/-- One symmetric bit on every pair of positions can define the full profile.
    This uses the freedom to choose the bit for a target. -/
theorem comparison (g : D → W → X → V) (here : W)
    (A : Property (Option D) W → Prop)
    (inc : ∀ R, Symmetric R → ∀ P, Admit (plus (view g R)) P → A P)
    (ref : ∀ P, A P → Admit (plus g) P)
    (i : D) (w : W) (c : (Set.range (g i w)).Countable) :
    Scott (installation D here) A (some i) w ↔
    Flag (installation D here) (plus g) (some i) w := by
  obtain ⟨R,s,iso⟩ := isolates _ c
  let T := plus (view g R)
  let Q := Point T (T (some i) w)
  have ad : A Q := inc R s _ (tests _ _)
  have exactQ (j v) (p : Q j v) : plus g j v = plus g (some i) w := by
    cases j with
    | none => exact Option.noConfusion p
    | some j =>
      have r : view g R j v = view g R i w := Option.some.inj p
      exact congrArg some (iso (g j v) (fun x y => Iff.of_eq (congrFun r (x,y))))
  rw [direct]
  constructor
  · intro h v r
    have ess : Essence (installation D here) A Q (some i) w :=
      ⟨rfl,fun Y y u l _ j _ p => (ref _ y _ _ _ _ (exactQ j l p)).mpr u⟩
    obtain ⟨j,b,p⟩ := h Q ad ess v r
    exact ⟨j,b,exactQ _ _ p⟩
  · intro h P b e v r
    obtain ⟨j,m,k⟩ := h v r
    exact ⟨j,m,(ref P b _ _ _ _ k).mpr e.1⟩

/-- For a surjective word the path can be fixed in advance. -/
theorem prior (e : V ≃ ℕ) :
    ∃ R : V → V → Prop, Symmetric R ∧
      ∀ f g : X → V, Function.Surjective f →
      (∀ x y, R (g x) (g y) ↔ R (f x) (f y)) → g = f := by
  let p := fun x => some (e x)
  refine ⟨path p,sym p,?_⟩
  intro f g onto eq
  have low (x n) (_ : p (f x) = some n) (k) (_ : k < n) : ∃ y, p (f y) = some k := by
    obtain ⟨y,h⟩ := onto (e.symm k)
    exact ⟨y,by simp [p,h]⟩
  funext x
  apply e.injective
  exact Option.some.inj (read_rank low eq _ x rfl)

end Comparison
end Trays

#print axioms Trays.Comparison.symmetric
#print axioms Trays.Comparison.sym
#print axioms Trays.Comparison.see
#print axioms Trays.Comparison.read_rank
#print axioms Trays.Comparison.ranks
#print axioms Trays.Comparison.isolates
#print axioms Trays.Comparison.comparison
#print axioms Trays.Comparison.prior
