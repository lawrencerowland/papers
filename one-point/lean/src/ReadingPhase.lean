import ObservedPhase
/-! Once the observed period is exact, a phase can be read from a finite observation. Long common windows force equality of phase. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {P X : Type} [TopologicalSpace P] [TopologicalSpace X] {T : X → X} {x y z : X}
variable {K V U : Set X} {n m k t : ℕ}
variable {d e : ℕ}
variable {Y : Type} [TopologicalSpace Y] {f : X → Y}

def decodes (T : X → X) (f : X → Y) (x : X) (d : ℕ) : Prop :=
  ∀ t, returnsAt T f x d t → d ∣ t

theorem phase_cover (c : Continuous T) (a : Minimal T) (p : 0 < d) (x y : X) :
    ∃ i < d, T^[i] y ∈ powerFibre T x d := by
  let F := ⋃ i ∈ Finset.range d, T^[i] ⁻¹' powerFibre T x d
  have h : IsClosed F := isClosed_biUnion_finset fun i _ => (power_closed _ _ _).preimage (c.iterate i)
  have w : y ∈ F := by
    by_contra b
    obtain ⟨n,_,l⟩ := a x _ h.isOpen_compl ⟨y,b⟩
    let i := (d-n%d)%d
    have j := Nat.mod_lt n p
    have u : d ∣ i+n := by
      by_cases e : n%d = 0
      · simp only [i,e,Nat.sub_zero,Nat.mod_self,Nat.zero_add]
        exact Nat.dvd_of_mod_eq_zero e
      · have q := Nat.mod_add_div n d
        have g : d-n%d < d := by omega
        rw [show i = d-n%d from Nat.mod_eq_of_lt g]
        have m : d-n%d+n = d+d*(n/d) := by omega
        rw [m]
        exact Nat.dvd_add (dvd_refl _) (Nat.dvd_mul_right _ _)
    apply l
    refine mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (Nat.mod_lt _ p),?_⟩
    exact subset_closure ⟨i+n,u,iterate_add_apply _ _ _ _⟩
  obtain ⟨i,e,u⟩ := mem_iUnion₂.mp w
  exact ⟨i,Finset.mem_range.mp e,u⟩

theorem phase_test [CompactSpace X] [T2Space X] [T2Space Y] (c : Continuous T)
    (a : Minimal T) (u : Continuous f) (p : 0 < d) (b : decodes T f x d)
    (l : y ∈ powerFibre T x d) (w : reportAt T f y = reportAt T f z)
    (h : T^[t] z ∈ powerFibre T x d) : d ∣ t :=
  b t (report_whole c u ⟨_,h,(report_future w t).symm⟩ (power_back c a p l))

theorem phase_reads [CompactSpace X] [T2Space X] [T2Space Y] (c : Continuous T)
    (a : Minimal T) (u : Continuous f) (p : 0 < d) (b : decodes T f x d)
    (l : y ∈ powerFibre T x d) (w : reportAt T f y = reportAt T f z) :
    z ∈ powerFibre T x d := by
  obtain ⟨i,r,g⟩ := phase_cover c a p x z
  have e : i = 0 := by_contra fun v => r.not_le (Nat.le_of_dvd (Nat.pos_of_ne_zero v)
    (phase_test c a u p b l w g))
  subst i
  exact g

theorem phase_clopen [CompactSpace X] [T2Space X] [T2Space Y] (c : Continuous T)
    (a : Minimal T) (u : Continuous f) (p : 0 < d) (b : decodes T f x d) :
    IsClopen (powerFibre T x d) := by
  let I := (Finset.range d).erase 0
  have eq : (powerFibre T x d)ᶜ = ⋃ i ∈ I, T^[i] ⁻¹' powerFibre T x d := by
    ext y
    constructor
    · intro h
      obtain ⟨i,r,g⟩ := phase_cover c a p x y
      exact mem_iUnion₂.mpr ⟨i,Finset.mem_erase.mpr
        ⟨by rintro rfl;exact h g,Finset.mem_range.mpr r⟩,g⟩
    · intro h l
      obtain ⟨i,r,g⟩ := mem_iUnion₂.mp h
      obtain ⟨j,m⟩ := Finset.mem_erase.mp r
      exact (Finset.mem_range.mp m).not_le (Nat.le_of_dvd (Nat.pos_of_ne_zero j)
        (phase_test c a u p b l rfl g))
  refine ⟨power_closed _ _ _,isClosed_compl_iff.mp ?_⟩
  rw [eq]
  exact isClosed_biUnion_finset fun i _ => (power_closed _ _ _).preimage (c.iterate i)

theorem phase_tail [CompactSpace X] [T2Space X] [T2Space Y] (c : Continuous T)
    (a : Minimal T) (u : Continuous f) (p : 0 < d) (b : decodes T f x d)
    (l : y ∈ powerFibre T x d) (w : ∀ i ≥ n, f (T^[i] y) = f (T^[i] z)) :
    z ∈ powerFibre T x d := by
  have r : d ∣ d*n := Nat.dvd_mul_right _ _
  have m : n ≤ d*n := Nat.le_mul_of_pos_left _ p
  have e : reportAt T f (T^[d*n] y) = reportAt T f (T^[d*n] z) := by
    funext i
    simpa only [reportAt,iterate_add_apply] using w (i+d*n) (by omega)
  exact power_incl c (phase_reads c a u p b (power_shift c r l) e)
    (power_back c a p (power_shift c r (power_start T z d)))

end
end Lens

#print axioms Lens.phase_cover
#print axioms Lens.phase_test
#print axioms Lens.phase_reads
#print axioms Lens.phase_clopen
#print axioms Lens.phase_tail
