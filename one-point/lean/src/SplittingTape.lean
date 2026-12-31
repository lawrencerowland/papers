import SplittingMarks
/-! An infinite compact set of tapes has a limit at which a single extra reading splits the set into two approaching parts. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open PiNat
variable [Layout] {i j k n t m : ℕ} {x y z a : Tape} {K U : Set Tape} {f : Tape → Bool}

theorem first_fixed (a x : Tape) (h : x ≠ a) :
    ∀ᶠ y : Tape in 𝓝 x, firstDiff y.val a.val = firstDiff x.val a.val := by
  let n := firstDiff x.val a.val
  have u : x.val ≠ a.val := fun e => h (Subtype.ext e)
  have w := (isOpen_cylinder _ x.val (n+1)).preimage
    (continuous_subtype_val (p:=fun x => x ∈ Orbit.sub baseTape))
  filter_upwards [w.mem_nhds (show x.val ∈ cylinder x.val (n+1) from self_mem_cylinder _ _)] with y b
  have d := mem_cylinder_iff.mp (show y.val ∈ cylinder x.val (n+1) from b)
  have g : y.val n ≠ a.val n := by rw [d _ (by omega)];exact apply_firstDiff_ne u
  apply le_antisymm
  · exact le_of_not_gt fun l => g (apply_eq_of_lt_firstDiff l)
  · exact (mem_cylinder_iff_le_firstDiff (fun e => g (congrFun e n)) n).mp
      fun i r => (d i (by omega)).trans (apply_eq_of_lt_firstDiff r)

theorem has_limit (v : IsCompact K) (e : K.Infinite) :
    ∃ a ∈ K, ∀ n : ℕ, ∃ y ∈ K, y ≠ a ∧ n ≤ firstDiff y.val a.val := by
  let r := e.natEmbedding K
  let q := fun i => (r i).val
  have b : Injective q := fun _ _ l => r.injective (Subtype.ext l)
  obtain ⟨a,d,φ,t,h⟩ := v.tendsto_subseq (fun i => (r i).property)
  refine ⟨a,d,fun n => ?_⟩
  have g := (continuous_subtype_val.tendsto a).comp h
  obtain ⟨m,w⟩ := eventually_atTop.1 (g.eventually
    ((isOpen_cylinder _ a.val n).mem_nhds (self_mem_cylinder _ _)))
  have j : ∃ i ≥ m, q (φ i) ≠ a := by
    by_contra! l
    exact (Nat.ne_of_lt (Nat.lt_succ_self m))
      (t.injective (b ((l m le_rfl).trans (l _ (Nat.le_succ _)).symm)))
  obtain ⟨i,l,u⟩ := j
  exact ⟨q (φ i),(r _).property,u,(mem_cylinder_iff_le_firstDiff
    (fun p => u (Subtype.ext p)) _).mp (w i l)⟩

theorem splitting_bit (v : IsCompact K) (e : K.Infinite) :
    ∃ (a : Tape) (f : Tape → Bool), quietOff f a ∧ twoSides K a f := by
  obtain ⟨a,d,h⟩ := has_limit v e
  choose g u ne p using h
  let b := fun i => firstDiff (g i).val a.val
  obtain ⟨φ,_,q⟩ := strictMono_subseq_of_id_le (u:=b) p
  let f := fun y : Tape => decide (firstDiff y.val a.val ∈ range (fun i => (b ∘ φ) (2*i)))
  refine ⟨a,f,fun x w => ?_,d,fun l => mem_closure_iff.mpr ?_⟩
  · apply tendsto_nhds_of_eventually_eq
    filter_upwards [first_fixed a x w] with y r
    dsimp only [f]
    rw [r]
  intro V o w
  obtain ⟨n,r⟩ := Orbit.neighbourhood o w
  have g' (i : ℕ) (l : n ≤ i) : g (φ i) ∈ V :=
    r _ (fun j h => apply_eq_of_lt_firstDiff (h.trans_le (l.trans (q.id_le i))))
  cases l
  · refine ⟨_,g' (2*n+1) (by omega),u _,ne _,decide_eq_false ?_⟩
    rintro ⟨i,s⟩
    have l' : 2*i = 2*n+1 := q.injective s
    omega
  · exact ⟨_,g' (2*n) (by omega),u _,ne _,decide_eq_true ⟨n,rfl⟩⟩
end
end Lens

#print axioms Lens.first_fixed
#print axioms Lens.has_limit
#print axioms Lens.splitting_bit
