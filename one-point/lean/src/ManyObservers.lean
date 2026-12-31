import ObserverSets
/-! Every compact set of observers identifying all open closures on the tape must intersect every preimage of the common cut. A single orbit of observers works. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {J : Set Tape}

theorem fixed_phase {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {T : X → X} (c : Continuous T) (m : Minimal T) (x y : X) (d t : ℕ)
    (p : 0 < d) (v : d ∣ t) :
    T^[t] y ∈ powerFibre T x d ↔ y ∈ powerFibre T x d := by
  refine ⟨fun h => ?_,fun h => power_shift c v h⟩
  have w : T^[t] y ∈ powerFibre T y d := power_shift c v (power_start T y d)
  exact power_incl c h (power_back c m p w)

theorem all_phases (h : identifies nextBit J) (n k : ℕ) :
    ∃ x ∈ J, nextBit^[n] x ∈ cut k := by
  obtain ⟨y,_,q⟩ := power_onto continuous_next tape_minimal
    (show 0 < n+1 by omega) (power_start nextBit origin (n+1))
  have u : (nextBit^[n] ⁻¹' cut k).Nonempty := by
    refine ⟨nextBit y,?_⟩
    change nextBit^[n+1] y ∈ cut k
    rw [q]
    exact power_start _ _ _
  obtain ⟨x,w,r⟩ := identifies_iff.mp h _ ((exact_cut k).2.preimage
    (continuous_next.iterate n)) u
  obtain ⟨t,⟨_,a⟩,b⟩ := central_multiple r (clock_pos k)
  refine ⟨_,w,(fixed_phase continuous_next tape_minimal origin _ _ _ (clock_pos k) b).mp ?_⟩
  change nextBit^[n] (nextBit^[t] x) ∈ cut k at a
  rwa [← iterate_add_apply,Nat.add_comm,iterate_add_apply] at a

theorem all_delays (h : identifies nextBit J) (w : IsCompact J) (n : ℕ) :
    ∃ x ∈ J, nextBit^[n] x ∈ alignedStarts := by
  let D (k : ℕ) := nextBit^[n] ⁻¹' cut k
  have e (F : Finset ℕ) : (J ∩ ⋂ i ∈ F, D i).Nonempty := by
    obtain ⟨x,b,q⟩ := all_phases h n (F.sup id)
    exact ⟨x,b,mem_iInter₂.mpr fun i j => cut_down (Finset.le_sup (f:=id) j) q⟩
  obtain ⟨x,b,q⟩ := w.inter_iInter_nonempty D
    (fun k => (cut_closed k).preimage (continuous_next.iterate _)) e
  exact ⟨_,b,mem_iInter.mpr fun k => mem_iInter.mp q k⟩

theorem infinitely_many (h : identifies nextBit J) : J.Infinite := by
  intro f
  choose z b w using all_delays h f.isCompact
  letI : Finite J := f
  obtain ⟨i,j,e,r⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (⟨z n,b n⟩ : J))
  have a : z i = z j := congrArg Subtype.val r
  exact e (one_date (z j) (show nextBit^[i] (z j) ∈ alignedStarts by rw [← a];exact w i) (w j))

theorem countable_observers (x : Tape) :
    ∃ J : Set Tape, J.Countable ∧ identifies nextBit J := by
  refine ⟨range (fun n : ℕ => nextBit^[n] x),countable_range _,
    dense_observers continuous_next tape_minimal ?_⟩
  apply dense_iff_inter_open.mpr
  intro U o g
  obtain ⟨i,_,v⟩ := tape_minimal x U o g
  exact ⟨_,v,mem_range_self _⟩
end
end Lens

#print axioms Lens.fixed_phase
#print axioms Lens.all_phases
#print axioms Lens.all_delays
#print axioms Lens.infinitely_many
#print axioms Lens.countable_observers
