import PowerFibre
/-! Recovering a finite phase from a continuous observation. The first admissible delay divides every admissible delay. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {P X : Type} [TopologicalSpace P] [TopologicalSpace X] {T : X → X} {x y z : X}
variable {K V U : Set X} {n m k t : ℕ}
variable {d e : ℕ}
variable {Y : Type} [TopologicalSpace Y] {f : X → Y}

def reportAt (T : X → X) (f : X → Y) (x : X) := fun n : ℕ => f (T^[n] x)

def returnsAt (T : X → X) (f : X → Y) (x : X) (d t : ℕ) : Prop :=
  reportAt T f (T^[t] x) ∈ reportAt T f '' powerFibre T x d

theorem report_cont (c : Continuous T) (u : Continuous f) : Continuous (reportAt T f) :=
  continuous_pi fun i => u.comp (c.iterate i)

theorem report_future (e : reportAt T f x = reportAt T f y) (t : ℕ) :
    reportAt T f (T^[t] x) = reportAt T f (T^[t] y) := by
  funext i
  simpa only [reportAt,iterate_add_apply] using congrFun e (i+t)

theorem returns_multiple (T : X → X) (f : X → Y) (x : X) (l : d ∣ t) :
    returnsAt T f x d t :=
  ⟨_,subset_closure ⟨t,l,rfl⟩,rfl⟩

theorem returns_coarser (w : returnsAt T f x d t) (l : e ∣ d) :
    returnsAt T f x e t := image_mono (power_down T x l) w

theorem report_whole [CompactSpace X] [T2Space Y] (c : Continuous T) (u : Continuous f)
    (w : reportAt T f (T^[t] y) ∈ reportAt T f '' powerFibre T x d)
    (v : z ∈ powerFibre T y d) :
    reportAt T f (T^[t] z) ∈ reportAt T f '' powerFibre T x d := by
  have b : powerFibre T y d ⊆ (reportAt T f ∘ T^[t]) ⁻¹' (reportAt T f '' powerFibre T x d) := by
    refine closure_minimal ?_ (((power_closed _ _ _).isCompact.image (report_cont c u)).isClosed.preimage
      ((report_cont c u).comp (c.iterate _)))
    rintro _ ⟨i,l,rfl⟩
    obtain ⟨a,g,r⟩ := w
    refine ⟨_,power_shift c l g,?_⟩
    dsimp only [comp_apply]
    rw [← iterate_add_apply,Nat.add_comm,iterate_add_apply]
    exact report_future r i
  exact b v

theorem returns_add [CompactSpace X] [T2Space X] [T2Space Y] (c : Continuous T)
    (a : Minimal T) (u : Continuous f) (p : 0 < d) (w : returnsAt T f x d t) :
    returnsAt T f x d (n+t) ↔ returnsAt T f x d n := by
  obtain ⟨y,h,e⟩ := w
  unfold returnsAt
  rw [iterate_add_apply,←report_future e]
  constructor
  · exact fun v => report_whole c u v (power_back c a p h)
  · exact fun v => report_whole c u v h

theorem phase_delay [CompactSpace X] [T2Space X] [T2Space Y] (c : Continuous T)
    (a : Minimal T) (u : Continuous f) (p : 0 < d) (x : X) :
    ∃ r : ℕ, 0 < r ∧ r ∣ d ∧ ∀ t, returnsAt T f x d t ↔ r ∣ t := by
  have non : ∃ r, 0 < r ∧ returnsAt T f x d r :=
    ⟨d,p,returns_multiple _ _ _ (dvd_refl _)⟩
  let r := Nat.find non
  have l : 0 < r ∧ returnsAt T f x d r := Nat.find_spec non
  have z (t : ℕ) : returnsAt T f x d t ↔ r ∣ t := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases g : r ≤ t
      · have m : t-r < t := by omega
        have b := returns_add (n:=t-r) c a u p l.2
        rw [Nat.sub_add_cancel g] at b
        rw [b,ih _ m]
        exact ⟨fun v => (Nat.sub_add_cancel g) ▸ Nat.dvd_add v (dvd_refl _),
          fun v => Nat.dvd_sub g v (dvd_refl _)⟩
      · by_cases e : t = 0
        · subst t
          exact iff_of_true (returns_multiple _ _ _ (dvd_zero d)) (dvd_zero r)
        have s := Nat.pos_of_ne_zero e
        exact iff_of_false (fun b => g (Nat.find_min' non ⟨s,b⟩)) (fun b => g (Nat.le_of_dvd s b))
  exact ⟨r,l.1,(z d).mp (returns_multiple _ _ _ (dvd_refl _)),z⟩

end
end Lens

#print axioms Lens.report_cont
#print axioms Lens.report_future
#print axioms Lens.returns_multiple
#print axioms Lens.returns_coarser
#print axioms Lens.report_whole
#print axioms Lens.returns_add
#print axioms Lens.phase_delay
