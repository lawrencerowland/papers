import ManyThick

/-! The action on one-sided binary diaries. Position zero belongs to the diary,
not to the acting semigroup. -/
namespace Inside
noncomputable section
open Set Function Filter Classical
attribute [local instance] Ultrafilter.addSemigroup

abbrev Word := ℕ → Bool

def recur (x : Word) := ∀ k : ℕ, ∃ D : ℕ, ∀ n : ℕ, ∃ r : ℕ, n ≤ r ∧ r ≤ n+D ∧
  ∀ i < k, x (r+i) = x i

def positions (x w : Word) (k : ℕ) : Days := {t | ∀ i < k, x (t.val+i) = w i}

theorem value {α : Type} [Finite α] (p : Beta) (f : ℕ+ → α) :
    ∃ a : α, ∀ᶠ (t : ℕ+) in p, f t = a := by
  obtain ⟨a,g⟩ := Ultrafilter.eq_pure_of_finite (p.map f)
  have e : {a} ∈ p.map f := by rw [g];exact Ultrafilter.mem_pure.mpr rfl
  exact ⟨a,e⟩

def act (p : Beta) (x : Word) : Word := fun i => choose (value p (fun t => x (t.val+i)))

variable {p q : Beta} {x y w : Word} {i k : ℕ} {b : Bool}

theorem seen (p : Beta) (x : Word) (i : ℕ) : ∀ᶠ (t : ℕ+) in p, x (t.val+i) = act p x i :=
  choose_spec (value p (fun t => x (t.val+i)))

theorem decided : act p x i = b ↔ ∀ᶠ (t : ℕ+) in p, x (t.val+i) = b := by
  constructor
  · rintro rfl
    exact seen p x i
  intro e
  obtain ⟨t,a,r⟩ := ((seen p x i).and e).exists
  exact a.symm.trans r

theorem block : positions x w k ∈ p ↔ ∀ i < k, act p x i = w i := by
  constructor
  · exact fun a i h => decided.mpr (Filter.mem_of_superset a (fun t g => g i h))
  intro h
  have e := (Filter.eventually_all_finite (Finset.range k).finite_toSet
    (p:=fun (i : ℕ) (t : ℕ+) => x (t.val+i) = w i) (l:=(p : Filter ℕ+))).mpr
    fun i a => decided.mp (h i (Finset.mem_range.mp a))
  exact e.mono fun _ g i s => g i (Finset.mem_range.mpr s)

theorem action (p q : Beta) (x : Word) : act (p+q) x = act p (act q x) := by
  funext i
  apply decided.mpr
  rw [Ultrafilter.eventually_add]
  refine (seen p (act q x) i).mono fun t g => ?_
  refine (seen q x (t.val+i)).mono fun s h => ?_
  change x (t.val+s.val+i) = _
  rw [show t.val+s.val+i = s.val+(t.val+i) by omega,h,g]

theorem principal (t : ℕ+) (x : Word) (i : ℕ) :
    act (pure t) x i = x (t.val+i) := decided.mpr (Filter.mem_pure.mpr rfl)

theorem same (h : p+p=p) (x : Word) : act p (act p x) = act p x := by
  rw [←action,h]

theorem agree (h : p+p=p) (x : Word) : {t : ℕ+ | x t.val = act p x t.val} ∈ p := by
  have g := seen p (act p x) 0
  rw [same h] at g
  exact ((seen p x 0).and g).mono fun t r => r.1.trans r.2.symm

theorem divisibility (h : p+p=p) (e : 0 < k) : ∀ᶠ (t : ℕ+) in p, k ∣ t.val := by
  let f : ℕ+ → Fin k := fun t => ⟨t.val%k,Nat.mod_lt _ e⟩
  obtain ⟨a,g⟩ := value p f
  have y : ∀ᶠ (t : ℕ+) in p+p, f t = a := by rw [h];exact g
  rw [Ultrafilter.eventually_add] at y
  refine y.mono (fun t z => ?_)
  obtain ⟨s,b,r⟩ := (z.and g).exists
  have w : (t.val+s.val)%k = s.val%k := congrArg Fin.val (b.trans r.symm)
  have l := Nat.div_add_mod (t.val+s.val) k
  have u := Nat.div_add_mod s.val k
  rw [w] at l
  refine ⟨(t.val+s.val)/k - s.val/k,?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

end
end Inside

#print axioms Inside.value
#print axioms Inside.seen
#print axioms Inside.decided
#print axioms Inside.block
#print axioms Inside.action
#print axioms Inside.principal
#print axioms Inside.same
#print axioms Inside.agree
#print axioms Inside.divisibility
