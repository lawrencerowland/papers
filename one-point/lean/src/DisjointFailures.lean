import LowPins
/-! Allow a bounded extra delay if the start heads for the deleted point. The remaining failures come from one finite interval of pin indices. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {K : Set RowState} {s v : Dressed} {i j k n m d t : ℕ} {g h : Hue} {a b : Badge}
variable {U V : Set RowState} {r l a₀ : ℕ}

theorem two_tries (u : K ⊆ rowSet) (c : Chorus.carries rowStep baseRow K)
    (o : IsOpen V) (w : K ∩ lightCutᶜ ⊆ V) (q : IsOpen U) (b : K ⊆ U) :
    Often (fun t => 0 < t ∧ rowStep^[t] baseRow ∈ V ∧ MapsTo (rowStep^[t]) K U) := by
  have r : K ⊆ V ∪ lightCut := by
    intro y h
    by_cases x : y ∈ lightCut
    · exact Or.inr x
    · exact Or.inl (w ⟨h,x⟩)
  let W := U ∩ (V ∪ lightCut) ∩ closeRow 2
  have a : IsOpen W := (q.inter (o.union light_clopen.2)).inter (closeRow_open _)
  have l : K ⊆ W := fun y h => ⟨⟨b h,r h⟩,closeRow_all _ (u h)⟩
  obtain ⟨i,_,p,_,s⟩ := (c.2.2 _ a l).late 0
  have g : MapsTo (rowStep^[i]) K (closeRow 2) := fun _ h => (s _ h).2
  have e : rowStep^[i] solitary ∈ V :=
    (s _ (show solitary ∈ K from every_badge u c litBadge)).1.2.resolve_right
      (fibre_dim u c le_rfl p g (end_in _) rfl)
  let D := (U ∩ (V ∪ lightCut)) ∩ rowStep^[i] ⁻¹' U ∩
    (lightCutᶜ ∪ rowStep^[i] ⁻¹' V)
  have j : IsOpen D := ((q.inter (o.union light_clopen.2)).inter
    (q.preimage (rowStep_cont.iterate _))).inter
    (light_clopen.compl.2.union (o.preimage (rowStep_cont.iterate _)))
  have d : K ⊆ D := by
    intro y h
    refine ⟨⟨⟨b h,r h⟩,(s _ h).1.1⟩,?_⟩
    by_cases m : y ∈ lightCut
    · have x : y ∈ K ∩ lightCut := ⟨h,m⟩
      rw [forced_single u c] at x
      exact Or.inr (show rowStep^[i] y ∈ V from (mem_singleton_iff.mp x).symm ▸ e)
    · exact Or.inl m
  obtain ⟨m,k⟩ := c.2.2 D j d
  refine ⟨m+i,fun n => ?_⟩
  obtain ⟨t,j,h,v,x,y⟩ := k n
  rcases x.1.1.2 with f|f
  · exact ⟨t,j,by omega,v,f,fun _ h => (y _ h).1.1.1⟩
  · refine ⟨i+t,by omega,by omega,by omega,?_⟩
    rw [iterate_add]
    exact ⟨x.2.resolve_left (fun z => z f),fun _ h => (y _ h).1.2⟩

def boundedMiss (K V : Set RowState) (n m t : ℕ) :=
  0 < t ∧ rowStep^[t] baseRow ∈ V ∧
    ∀ y ∈ K, rowStep^[t] y ∉ V → ∃ i, n ≤ i ∧ i < m ∧ y = studs i

theorem range_of_misses (u : K ⊆ rowSet) (c : Chorus.carries rowStep baseRow K)
    (o : IsOpen V) (w : K ∩ lightCutᶜ ⊆ V) (n : ℕ) :
    ∃ m ≥ n, Often (boundedMiss K V n m) := by
  let U := (V ∪ lightCut) ∩ closeRow (n+2)
  have b : IsOpen U := (o.union light_clopen.2).inter (closeRow_open _)
  have g : K ⊆ U := by
    intro y h
    refine ⟨?_,closeRow_all _ (u h)⟩
    by_cases x : y ∈ lightCut
    · exact Or.inr x
    · exact Or.inl (w ⟨h,x⟩)
  obtain ⟨m,r⟩ := limit_reader (two_tries u c o w b g) (fun _ e => e.1)
  refine ⟨max n m,le_max_left _ _,r.weaken ?_⟩
  rintro t ⟨⟨p,q,h⟩,d,j,z,F,f,a⟩
  have k : MapsTo (rowStep^[t]) K (closeRow (n+2)) := fun _ s => (h s).2
  have e (i : ℕ) (z : i < n+2) := keep_low u c (by omega : 2 ≤ n+2) p k z
  refine ⟨p,q,fun y l v => ?_⟩
  have x := (h l).1.resolve_left v
  obtain ⟨s,w,rfl⟩ := u l
  have g : ∃ i, s = bare (pin i) := by
    rcases w.1 with ⟨g,r⟩|⟨i,r⟩
    · exact (fibre_dim u c (by omega) p k w
        (congrArg (fun y : RowLabel => y.2.1) r.symm) x).elim
    · have m := w.2.resolve_right (fun b => pin_colour i
        (congrArg (fun y : RowLabel => y.2.1) (r.trans b)))
      exact ⟨i,Prod.ext r.symm m⟩
  obtain ⟨i,rfl⟩ := g
  refine ⟨i,le_of_not_gt fun l => e i (by omega : i < n+2) x,?_,rfl⟩
  exact lt_of_not_ge fun t => high_dim j f a (z.trans ((le_max_right n m).trans t))
    (e 0 (by omega)) x
end
end Lens

#print axioms Lens.two_tries
#print axioms Lens.range_of_misses
