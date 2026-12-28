import Uniform
open Set Function
namespace DayZero
variable {n m k l b t i j r s u v p q a d h z : ℕ}

open Mark

open TopologicalSpace Topology

def after (A : Set ℕ) (n : ℕ) := {t | 0 < t ∧ n+t ∈ A}

def dcS (A : Set ℕ) :=
  ∃ (E : Type) (_ : TopologicalSpace E) (_ : CompactSpace E) (_ : MetrizableSpace E)
    (T : E → E), Continuous T ∧ Minimal T ∧
    ∃ (x : E) (U : Set E), IsOpen U ∧ x ∈ U ∧
      ∀ t : ℕ, 0 < t → T^[t] x ∈ U → t ∈ A

def here (a : ℕ) (p : 0 < a) : Point :=
  ⟨cut (edit a) a,forward (edits_live p) a⟩

def event := {x : Point | x.val 0 = red}

theorem event_open : IsOpen event :=
  (isOpen_discrete {red}).preimage ((continuous_apply (π:=fun _ : ℕ => Mark) 0).comp
    (continuous_subtype_val (p:=fun y => y ∈ language)))

theorem observes (h : 0 < a) : here a h ∈ event := by
  change edit a (a+0) = red
  rw [Nat.add_zero,hit]

theorem event_day (t : ℕ) : step^[t] original ∈ event ↔ t ∈ redDays := by
  change (step^[t] original).val 0 = red ↔ diary t = red
  rw [evaluation,cut,Nat.add_zero]
  rfl

theorem coincides (h : 0 < a) (l : width a ≤ t) : step^[t] (here a h) = step^[a+t] original := by
  apply Subtype.ext
  rw [evaluation,evaluation]
  change cut (cut (edit a) a) t = cut diary (a+t)
  rw [slice]
  funext i
  exact eventually_plain h (by omega : width a ≤ a+t+i)

theorem no_period (p : 0 < a) (e : 0 < d) : step^[d] (here a p) ≠ here a p := by
  intro g
  apply aperiodic e (a+width a)
  intro t l
  let i := t-a
  have h : a+i = t := by dsimp only [i];omega
  have v : width a ≤ i := by omega
  have u := congrArg (step^[i]) g
  rw [← iterate_add_apply,coincides p (show width a ≤ i+d by omega),
      coincides p v,← Nat.add_assoc,h] at u
  have w := congrArg (fun x : Point => x.val 0) u
  dsimp only at w
  rw [evaluation,evaluation,cut,cut,Nat.add_zero,Nat.add_zero] at w
  exact w

theorem prepared (p : 0 < a) :
    ∃ V : Set Point, IsOpen V ∧ here a p ∈ V ∧ V ⊆ event ∧
      ∀ t : ℕ, 0 < t → step^[t] (here a p) ∈ V → t ∈ after redDays a := by
  let f := fun i => step^[i+1] (here a p)
  let H := f '' (Finset.range (width a) : Set ℕ)
  have c : IsClosed H := ((Finset.finite_toSet _).image f).isClosed
  refine ⟨event ∩ Hᶜ,event_open.inter c.isOpen_compl,⟨observes p,?_⟩,inter_subset_left _ _,?_⟩
  · rintro ⟨i,_,g⟩
    exact no_period p (Nat.succ_pos i) g
  intro t k d
  have l : width a ≤ t := by
    by_contra h
    exact d.2 (show step^[t] (here a p) ∈ H from
      ⟨t-1,Finset.mem_range.mpr (by omega),by dsimp only [f];rw [show t-1+1=t by omega]⟩)
  refine ⟨k,(event_day _).mp ?_⟩
  rw [← coincides p l]
  exact d.1

theorem shifts (p : 0 < a) : dcS (after redDays a) := by
  obtain ⟨V,v,h,_,w⟩ := prepared p
  exact ⟨Point,inferInstance,inferInstance,inferInstance,step,step_cont,every_orbit,
         here a p,V,v,h,w⟩

end DayZero

#print axioms DayZero.event_open
#print axioms DayZero.observes
#print axioms DayZero.event_day
#print axioms DayZero.coincides
#print axioms DayZero.no_period
#print axioms DayZero.prepared
#print axioms DayZero.shifts
