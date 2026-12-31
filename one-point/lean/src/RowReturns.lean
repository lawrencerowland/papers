import RowCylinder
/-! Bounded waits for any single label and for the entire row at once. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {g h : Hue} {y z : RowLabel} {F G : RowLabel → RowLabel}
variable {s v w : Dressed} {A B : Dressed → Dressed} {d : ℕ}
variable {U V : Set RowWord} {D : Set Dressed} {u : RowWord}

def rowShift (u : RowWord) : RowWord := fun i => u (i+1)

theorem rowShift_cont : Continuous rowShift :=
  continuous_pi fun i => continuous_apply (i+1)

theorem rowShift_at (u : RowWord) (t i : ℕ) : rowShift^[t] u i = u (t+i) := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    rw [iterate_succ_apply']
    exact (ih (i+1)).trans (congrArg u (by omega))

theorem see_label (o : IsOpen U) (a : sequenceOf v ∈ U) (y : Dressed) :
    Often (fun t => 0 < t ∧ rowShift^[t] (sequenceOf y) ∈ U) := by
  have b : sequenceOf '' {v} ⊆ U := by simpa using a
  obtain ⟨m,e⟩ := finite_glance isCompact_singleton o b
  obtain ⟨n,u⟩ := many_orders (fun d => (m,@slideBy (reach (m+1)) d)) m
  refine ⟨2^n+2^n,fun r => ?_⟩
  obtain ⟨A,_,c⟩ := u r
  obtain ⟨d,h⟩ := dress_slide m (A y).1 v
  obtain ⟨t,l,g,pos,w⟩ := c d
  refine ⟨t,l,by omega,pos,e _ v rfl h _ ?_⟩
  exact fun i p => (rowShift_at _ _ _).trans (w i p _)

theorem see_row (o : IsOpen U) (a : sequenceOf '' dressedRow ⊆ U) :
    Often (fun t => 0 < t ∧ ∀ y ∈ insert (bare seedLabel) dressedRow,
      rowShift^[t] (sequenceOf y) ∈ U) := by
  obtain ⟨m,e⟩ := finite_glance dressed_compact o a
  obtain ⟨n,u⟩ := many_orders (fun d => (m,@mendBy (reach (m+1)) d)) m
  refine ⟨2^n+2^n,fun r => ?_⟩
  obtain ⟨A,q,c⟩ := u r
  obtain ⟨F,f,b,gnd⟩ := ground q
  obtain ⟨d,h⟩ := dress_mend f b m
  obtain ⟨t,l,g,v,w⟩ := c d
  refine ⟨t,l,by omega,v,fun y p => ?_⟩
  obtain ⟨z,s,q⟩ := h y p
  rw [← gnd y] at q
  exact e _ _ s q _ (fun i j => (rowShift_at _ _ _).trans (w i j y))

def rowHull := closure (range (fun t : ℕ => rowShift^[t] (sequenceOf (bare seedLabel))))
abbrev RowState := ↥rowHull

instance rowCompact : CompactSpace RowState :=
  isCompact_iff_compactSpace.mp (show IsClosed rowHull from isClosed_closure).isCompact

theorem row_into (y : Dressed) : sequenceOf y ∈ rowHull := by
  apply mem_closure_iff.mpr
  intro U o g
  obtain ⟨t,_,_,v⟩ := (see_label o g (bare seedLabel)).late 0
  exact ⟨_,v,_,rfl⟩

def rowInit (y : Dressed) : RowState := ⟨_,row_into y⟩

theorem rowInit_cont : Continuous rowInit := seq_cont.subtype_mk _

theorem rowInit_inj : Injective rowInit :=
  fun _ _ e => congrFun (congrArg Subtype.val e) 0

theorem row_inward : MapsTo rowShift rowHull rowHull := by
  have u : rowShift '' rowHull ⊆ rowHull :=
    (image_closure_subset_closure_image rowShift_cont).trans
      (closure_mono (by
        rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
        exact ⟨n+1,iterate_succ_apply' _ _ _⟩))
  exact fun _ a => u (mem_image_of_mem _ a)

def rowStep (u : RowState) : RowState := ⟨_,row_inward u.property⟩

theorem rowStep_cont : Continuous rowStep :=
  (rowShift_cont.comp continuous_subtype_val).subtype_mk _

theorem row_step (u : RowState) (n : ℕ) :
    (rowStep^[n] u).val = rowShift^[n] u.val :=
  (show Semiconj (@Subtype.val _ (fun x => x ∈ rowHull)) rowStep rowShift from
    fun _ => rfl).iterate_right n u
end
end Lens

#print axioms Lens.rowShift_cont
#print axioms Lens.rowShift_at
#print axioms Lens.see_label
#print axioms Lens.see_row
#print axioms Lens.row_into
#print axioms Lens.rowInit_cont
#print axioms Lens.rowInit_inj
#print axioms Lens.row_inward
#print axioms Lens.rowStep_cont
#print axioms Lens.row_step
