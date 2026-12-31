import ReturnPairs
/-! The start lies off a closed constraint satisfied by every minimal pair. The positive pair orbit then has empty interior. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
variable {T : X → X} {S : Y → Y} {x a : X} {y b : Y} {U V K : Set X} {W : Set Y}
variable {R D : Set (X × Y)} {p : Inside.Beta} {n : ℕ}

theorem fixed_dense (r : Continuous S) (g : Minimal S) (e : p+p=p)
    (o : IsOpen W) (v : y ∈ W) : ∃ b ∈ W, travel S p b = b := by
  let z := travel S p y
  have d : travel S p z = z := congrFun (travel_idem r e) y
  obtain ⟨k,_,a⟩ := g z W o ⟨y,v⟩
  refine ⟨_,a,tendsto_nhds_unique (travel_at S p (S^[k] z)) ?_⟩
  have b : Tendsto (fun t : ℕ+ => S^[k] (S^[t.val] z)) (p : Filter ℕ+) (𝓝 (S^[k] z)) := by
    have u := travel_at S p z
    rw [d] at u
    exact ((r.iterate k).tendsto _).comp u
  exact b.congr' (eventually_of_forall fun t => (Function.Commute.refl S).iterate_iterate k t.val z)

theorem fixed_back (c : Continuous T) (r : Continuous S) (e : p+p=p)
    (f : travel T p a = a) (d : travel S p b = b) (u : 0 < n)
    (h : (T^[n] a,S^[n] b) ∈ pairTrace T x S y) :
    (a,b) ∈ pairTrace T x S y := by
  have l := (travel_at T p a).prod_mk_nhds (travel_at S p b)
  rw [f,d] at l
  apply isClosed_closure.mem_of_tendsto l
  refine (Inside.divisibility e u).mono fun t j => ?_
  have q : n ≤ t.val := Nat.le_of_dvd t.property j
  have b' := pair_move c r (t.val-n) h
  rw [←iterate_add_apply,←iterate_add_apply,Nat.sub_add_cancel q] at b'
  exact b'

theorem thin_pair_trace (c : Continuous T) (m : Minimal T)
    (r : Continuous S) (g : Minimal S) (d : IsClosed D) (s : (x,y) ∉ D)
    (h : ∀ L, Inside.minimalLeft L → ∀ p ∈ L, p+p=p → travel T p x = x →
      ∀ b, travel S p b = b → (x,b) ∈ pairTrace T x S y → (x,b) ∈ D) :
    Dense (pairTrace T x S y)ᶜ := by
  apply dense_iff_inter_open.mpr
  rintro A o ⟨⟨a,b⟩,l⟩
  by_contra f
  have u : A ⊆ pairTrace T x S y := fun z i => by_contra fun q => f ⟨z,i,q⟩
  obtain ⟨_,w,n,k,rfl⟩ := mem_closure_iff.mp (u l) A o l
  obtain ⟨M,_,j⟩ := Inside.choose_minimal (show Inside.leftIdeal univ from
    ⟨univ_nonempty,fun _ _ _ => mem_univ _⟩)
  obtain ⟨p,bp,e,t⟩ := fixed_in_each c m x j
  have op : IsOpen {z : Y | (x,z) ∉ D ∧ (T^[n] x,S^[n] z) ∈ A} :=
    (d.isOpen_compl.preimage (continuous_const.prod_mk continuous_id)).inter
      (o.preimage (continuous_const.prod_mk (r.iterate n)))
  obtain ⟨v,⟨i,a⟩,z⟩ := fixed_dense r g e op (show y ∈ _ from ⟨s,w⟩)
  exact i (h _ j p bp e t v z (fixed_back c r e t z k (u a)))
end
end Lens

#print axioms Lens.fixed_dense
#print axioms Lens.fixed_back
#print axioms Lens.thin_pair_trace
