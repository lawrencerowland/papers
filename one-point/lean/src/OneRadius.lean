import SpineMarks
import MovingCore
/-! A single mark can be chosen anew for every accuracy. It comes close with bounded waits, even though the entire compact set contains no proximal mark. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {p q : Inside.Beta} {L R : Set Inside.Beta} {s : Dressed} {t : ℕ}
variable {g h : Hue} {i j k n : ℕ} {U V : Set RowState}

theorem spine_delay (i : ℕ) (o : IsOpen U) (w : spine 0 ∈ U)
    (d : spine (dot (i+1)) ∈ U) :
    ∃ t : ℕ, rowStep^[t] (spine 0) ∈ U ∧ rowStep^[t] (spine (delayBit i)) ∈ U := by
  obtain ⟨V,b,rfl⟩ := isOpen_induced_iff.mp o
  choose k a r using fun m => do_later (0,.inl i) m
  have h (g : Hue) :
      Tendsto (fun m => (rowStep^[2^k m] (spine g)).val) atTop
        (𝓝 ((spine (strikeBits i g)).val)) := by
    rw [tendsto_pi_nhds]
    intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop j] with m l
    have z := (l.trans (a m)).trans_lt (Nat.lt_two_pow (k m))
    unfold spine
    rw [row_advance,seq_after _ z,r,play_on_spine]
    rfl
  have h' := h 0
  have t : strikeBits i 0 = 0 := by funext;simp [strikeBits]
  rw [t] at h'
  have g := h (delayBit i)
  rw [strike_low] at g
  obtain ⟨j,u,v⟩ := ((h'.eventually (b.mem_nhds w)).and (g.eventually (b.mem_nhds d))).exists
  exact ⟨_,u,v⟩

theorem one_for_each (o : IsOpen U) (w : spine 0 ∈ U) :
    ∃ z ∈ spineMarks, Often fun t => 0 < t ∧ rowStep^[t] (spine 0) ∈ U ∧ rowStep^[t] z ∈ U := by
  have d := (spine_cont.continuousAt.tendsto.comp late_digit).eventually (o.mem_nhds w)
  obtain ⟨i,l⟩ := d.exists
  obtain ⟨t,a,r⟩ := spine_delay i o w l
  let z := spine (delayBit i)
  have y : z ∈ spineMarks := Or.inr ⟨i,rfl⟩
  refine ⟨z,y,?_⟩
  apply (often_ideals (A:={n | 0 < n ∧ rowStep^[n] (spine 0) ∈ U ∧ rowStep^[n] z ∈ U})).mpr
  intro M v
  obtain ⟨p,b,h⟩ := common_fixer.mp together_changes _ v
  let W := (rowStep^[t]) ⁻¹' U
  have g : IsOpen W := o.preimage (rowStep_cont.iterate _)
  have e := h _ (mem_insert (spine 0) finChanges)
  have f := h z (mem_insert_of_mem _ (on_changes y))
  have j := inter_mem (hit_open (x:=spine 0) g (e.symm ▸ a : travel rowStep p (spine 0) ∈ W))
    (hit_open (x:=z) g (f.symm ▸ r : travel rowStep p z ∈ W))
  by_cases m : t = 0
  · subst t
    exact ⟨p,b,Filter.mem_of_superset j fun n r => ⟨n.property,r.1.2,r.2.2⟩⟩
  let s : ℕ+ := ⟨t,Nat.pos_of_ne_zero m⟩
  refine ⟨_,v.1.2 (pure s) _ b,(pure_shift s p _).mpr (Filter.mem_of_superset j ?_)⟩
  intro n u
  exact ⟨(s+n).property,by rw [PNat.add_coe,iterate_add_apply];exact u.1.2,
    by rw [PNat.add_coe,iterate_add_apply];exact u.2.2⟩
end
end Lens

#print axioms Lens.spine_delay
#print axioms Lens.one_for_each
