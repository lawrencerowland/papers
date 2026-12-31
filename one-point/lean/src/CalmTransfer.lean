import NeutralIdeal
/-! The first transfer retains the selected point as well as the whole section. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable [Layout] {k l i j a b r n m t : ℕ} {z g h : Hue} {s : Word} {A B : Bank}
variable {u v : Tag} {K U V : Set Tape} {x y : Tape} {P : Inside.Beta} {L : Set Inside.Beta}

def orbitUpper (P : Inside.Beta) (K : Set Tape) :=
  ∀ V, IsOpen V → K ⊆ V → ∀ᶠ t : ℕ+ in P, MapsTo nextBit^[t.val] K V

def inBoth (K : Set Tape) (x : Tape) (t n : ℕ) :=
  ∀ J ∈ ({K,{x}} : Set (Set Tape)), MapsTo nextBit^[t] J (torch ∩ (Subtype.val ⁻¹' traces J n))

theorem calm_prefix (b : tapeWorks A K) (a : x ∈ K)
    (e : P+P=P) (r : ∀ n, calmTimes n ∈ P)
    (l : travel nextBit P (beginTape A) = x) (w : orbitUpper P K) (n : ℕ) :
    ∃ t, p n ∣ t ∧ ¬slot t ∧
      (∀ i < n, ∀ u v : Tag, reel u (t+i) = reel v (t+i)) ∧
      nextBit^[5*t] (beginTape A) ∈ torch ∩ (Subtype.val ⁻¹' traces {x} n) ∧
      inBoth K x (5*t) n := by
  let D (J : Set Tape) := torch ∩ (Subtype.val ⁻¹' traces J n)
  have o (J) : IsOpen (D J) := torch_clopen.2.inter ((traces_open _ _).preimage continuous_subtype_val)
  have d : x ∈ D {x} := ⟨b.1 a,traces_of (mem_singleton _) n⟩
  have i : travel nextBit P x = x := by
    nth_rw 1 [← l]
    exact (congrFun (travel_idem continuous_next e) _).trans l
  have q := (travel_at nextBit P (beginTape A)).eventually ((o _).eventually_mem (l.symm ▸ d : travel nextBit P (beginTape A) ∈ D {x}))
  have h := (travel_at nextBit P x).eventually ((o _).eventually_mem (by rwa [i] : travel nextBit P x ∈ D {x}))
  have u := w _ (o K) (fun z v => ⟨b.1 v,traces_of v n⟩)
  obtain ⟨j,⟨t,s,g,f,p'⟩,z,y,c⟩ := ((return_calm e r b (l.symm ▸ a) n).and (q.and (h.and u))).exists
  change nextBit^[j.val] (beginTape A) ∈ D {x} at z
  change nextBit^[j.val] x ∈ D {x} at y
  rw [s] at z y c
  refine ⟨t,g,f,p',z,?_⟩
  rintro J (rfl|h')
  · exact c
  rw [mem_singleton_iff] at h'
  subst J
  rintro z' rfl
  exact y

theorem calm_view (b : tapeWorks A K) (a : x ∈ K)
    (e : P+P=P) (r : ∀ n, calmTimes n ∈ P)
    (l : travel nextBit P (beginTape A) = x) (w : orbitUpper P K) (n : ℕ) :
    ∃ (v : Tag) (d : Hue × Hue), stream (dress v d) ∈ traces {x} n ∧
      ∀ J ∈ ({K,{x}} : Set (Set Tape)), ∀ u c,
        present J u c → stream (dress v (d+c)) ∈ traces J n := by
  obtain ⟨t,q,f,i,v,h⟩ := calm_prefix b a e r l w n
  obtain ⟨u,g,z,o⟩ := grid (dark A) q
  have d := (lit_from _ _).mp v.1
  refine ⟨u,(g,z),traces_take v.2 ?_,fun J j y c b' => ?_⟩
  · intro k k'
    symm
    rw [nextBit,Orbit.evaluate]
    change stream (reel (dark A)) (5*t+k) = _
    rw [stream_shift _ q f k']
    refine stream_fit (fun l s => ?_) k'
    rw [shift,dressed_grid o d s]
  obtain ⟨p',a',l'⟩ := b'
  have lp := (lit_now l' t).mp (h J j a').1
  have m := dressed_transfer (h:=0) q o d lp (fun l s => by rw [i l s y (dark A),plain])
  change fit n _ (dress u ((g,z)+c+0)) at m
  rw [add_zero] at m
  refine traces_take (h J j a').2 (fun l s => ?_)
  symm
  rw [nextBit,Orbit.evaluate,l',stream_shift _ q f s]
  exact stream_fit m s

theorem calm_label (b : tapeWorks A K) (a : x ∈ K)
    (e : P+P=P) (r : ∀ n, calmTimes n ∈ P)
    (l : travel nextBit P (beginTape A) = x) (w : orbitUpper P K) :
    ∃ (v : Tag) (d : Hue × Hue), present {x} v d ∧
      ∀ J ∈ ({K,{x}} : Set (Set Tape)), ∀ u c,
        present J u c → present J v (d+c) := by
  choose T F h j using calm_view b a e r l w
  let V := fun n => (T n,F n)
  obtain ⟨z,_,φ,s,p⟩ := isCompact_univ.tendsto_subseq (fun n => mem_univ (V n))
  refine ⟨z.1,z.2,to_plan isClosed_singleton s ((stream_cont.comp dress_cont).continuousAt.tendsto.comp p)
    (fun i => h (φ i)),fun J i u c d => ?_⟩
  have g : IsClosed J := by
    simp only [mem_insert_iff,mem_singleton_iff] at i
    rcases i with rfl|rfl
    · exact b.2.1
    · exact isClosed_singleton
  let G := fun q : Tag × Hue × Hue => (q.1,q.2+c)
  have f : Continuous G := continuous_fst.prod_mk (continuous_snd.add continuous_const)
  exact to_plan g s (((stream_cont.comp dress_cont).comp f).continuousAt.tendsto.comp p)
    (fun k => j (φ k) J i _ _ d)

end
end Lens

#print axioms Lens.calm_prefix
#print axioms Lens.calm_view
#print axioms Lens.calm_label
