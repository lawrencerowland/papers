import BinaryLamp
/-! A much stronger comparison than agreeing on most days. Differences can be confined eventually to every period, and their successive gaps tend to infinity. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {E : Shade → Set P}

def differences (x y : Word) := {i | x i ≠ y i}

def farApart (D : Dates) := ∀ h : ℕ, ∃ N, ∀ a ≥ N, a ∈ D → ∀ b ∈ D, a < b → a+h < b

def confined (D : Dates) := ∀ m, ∃ N, ∀ t ≥ N, t ∈ D → p m ∣ t

theorem separated {D : Dates} (e : confined D) : farApart D := by
  intro h
  obtain ⟨N,v⟩ := e h
  refine ⟨N,fun a l m b j t => ?_⟩
  have u := Nat.le_of_dvd (Nat.sub_pos_of_lt t)
    (Nat.dvd_sub t.le (v _ (l.trans t.le) j) (v _ l m))
  have := grows h
  omega

theorem small {D : Dates} (e : farApart D) : ¬PS D := by
  rintro ⟨h,b⟩
  obtain ⟨n,w⟩ := e (h+h+1)
  obtain ⟨a,l,u⟩ := b n (h+1)
  obtain ⟨i,f,p',d⟩ := u a le_rfl (by omega)
  obtain ⟨j,g,q,r⟩ := u (a+h+1) (by omega) (by omega)
  have := w i (by omega) f j g (by omega)
  omega

theorem comparison {x y : Word} (v : Uniform y) (b : y 0 = true)
    (q : ¬PS (differences x y)) : x ∈ DC := by
  let D := {t | 0 < t ∧ x t ≠ y t}
  have l : ¬PS D := fun s => q (s.up fun _ h => h.2)
  let S := {i | y i = true}
  have h : positive S := fun n => (v n).weaken fun _ e j p h => (e _ p).trans h
  obtain ⟨w,u,m,a⟩ := ((positive_power h).delete l).keep 0
  apply binary.mpr
  refine ⟨w,u,(a _ le_rfl).mpr ⟨b,fun e => Nat.lt_irrefl _ e.1⟩,fun n p' e =>
    ⟨p',?_⟩⟩
  have d := m n e
  have q : x n = y n := by_contra fun s => d.2 ⟨p',s⟩
  exact q.trans d.1

theorem small_chart (o : IsClopen V) (z : Hue) :
    ∃ i n, resolved n V ∧ ask i = {c | take n c = take n z} := by
  obtain ⟨n,p'⟩ := resolution o
  have v : IsClopen {c | take n c = take n z} :=
    ⟨isClosed_singleton.preimage (take_cont _),(isOpen_discrete ({take n z} : Set (Chips n))).preimage (take_cont n)⟩
  obtain ⟨i,h⟩ := named v
  exact ⟨i,n,p',h⟩

end
end Lens

#print axioms Lens.separated
#print axioms Lens.small
#print axioms Lens.comparison
#print axioms Lens.small_chart
