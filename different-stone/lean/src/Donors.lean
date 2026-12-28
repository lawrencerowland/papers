import Palette

/- Take a letter a with more than one occurrence pattern. Let F consist
   of the rows attaining a minimal pattern I. Pick one gain r(j) in each
   of the other patterns. The symbols there use an entire palette D. -/
open Finset
open scoped Classical BigOperators
namespace Trays
namespace Rigidity
variable {X V : Type*} {q : ℕ} {S F : Finset (X → V)} {D : Finset V}
  {a b : V} {I J : Set X} {x y : X} {w z : X → V}

structure Split (q : ℕ) (S F : Finset (X → V)) (a : V) (I : Set X) : Prop where
  t : Tight q S
  two : 2 ≤ q
  var : Varies S a
  hi : I ∈ patterns a S
  low : ∀ J ∈ patterns a S, ¬ J < I
  eq : F = part a I S

abbrev Other (S : Finset (X → V)) (a : V) (I : Set X) :=
  ↥((patterns a S).erase I)

structure Key (q : ℕ) (F : Finset (X → V)) (a : V) (D : Finset V) : Prop where
  size : D.card = q
  out : a ∉ D
  separates : ∀ {w z}, w ∈ F → z ∈ F →
    ∀ c : V → Fin q, Set.InjOn c ↑D → (∀ x, c (z x) = c (w x)) → z = w

variable (s : Split q S F a I)

theorem Split.fine : Tight (q-1) F := s.eq.symm ▸ s.t.slice s.two s.var s.hi
theorem Split.cost : F.card = q.factorial := by rw [s.eq,s.t.sizes s.var s.hi]
theorem Split.sub (hw : w ∈ F) : w ∈ S ∧ places a w = I := by
  rw [s.eq] at hw
  exact mem_filter.mp hw

theorem Split.foreign (_hw : w ∈ F) (hz : z ∈ S) (ne : z ≠ w)
    (col : V → Fin q) (same : ∀ x, col (z x) = col (w x))
    (local' : ∀ v ∈ F, (∀ x, col (v x) = col (w x)) → v = w) :
    places a z ∈ (patterns a S).erase I := by
  apply mem_erase.mpr
  refine ⟨?_,mem_image_of_mem _ hz⟩
  intro e
  exact ne (local' z (by rw [s.eq]; exact mem_filter.mpr ⟨hz,e⟩) same)

theorem Split.number : Fintype.card (Other S a I) = q := by
  rw [Fintype.card_coe,card_erase_of_mem s.hi,s.t.pattern_count s.var]
  exact Nat.add_sub_cancel _ _

theorem Split.gains (j : Other S a I) : ∃ x, x ∈ j.val ∧ x ∉ I := by
  obtain ⟨n,m⟩ := mem_erase.mp j.property
  exact Set.not_subset.mp (fun le => s.low _ m (lt_of_le_of_ne le n))

noncomputable def Split.r (j : Other S a I) : X :=
  Classical.choose (s.gains j)

theorem Split.gain (j : Other S a I) : s.r j ∈ j.val ∧ s.r j ∉ I :=
  Classical.choose_spec (s.gains j)

theorem Split.off (hw : w ∈ F) (j : Other S a I) : w (s.r j) ≠ a := by
  intro eq
  exact (s.gain j).2 ((congrArg (fun K => s.r j ∈ K) (s.sub hw).2).mp eq)

theorem Split.at_gain {j : Other S a I} (hz : z ∈ part a j.val S) :
    z (s.r j) = a := by
  change s.r j ∈ places a z
  rw [(mem_filter.mp hz).2]
  exact (s.gain j).1

theorem Split.other_size (j : Other S a I) : (part a j.val S).card = F.card := by
  rw [s.t.sizes s.var (mem_erase.mp j.property).2,s.cost]

theorem Split.onto (k : Key q F a D) (hw : w ∈ F) (hb : b ∈ D) :
    ∃ j : Other S a I, w (s.r j) = b := by
  obtain ⟨c,hc,ab,only⟩ := exclusive k.size s.two k.out hb
  obtain ⟨z,hz,ne,eq⟩ := mate s.t.hidden (s.sub hw).1 c
  let j : Other S a I := ⟨places a z,s.foreign hw hz ne c eq
    (fun _ h => k.separates hw h c hc)⟩
  have e := s.at_gain (j:=j) (z:=z) (mem_filter.mpr ⟨hz,rfl⟩)
  have f : c (w (s.r j)) = c b := (eq (s.r j)).symm.trans ((congrArg c e).trans ab)
  exact ⟨j,(only _ f).resolve_left (s.off hw j)⟩

theorem Split.labels (k : Key q F a D) (hw : w ∈ F) :
    (univ.image fun j : Other S a I => w (s.r j)) = D := by
  symm
  apply eq_of_subset_of_card_le
  · intro b hb
    obtain ⟨j,e⟩ := s.onto k hw hb
    exact mem_image.mpr ⟨j,mem_univ _,e⟩
  exact card_image_le.trans (by rw [card_univ,s.number,k.size])

theorem Split.label (k : Key q F a D) (hw : w ∈ F) (j : Other S a I) :
    w (s.r j) ∈ D := by
  rw [←s.labels k hw]
  exact mem_image_of_mem _ (mem_univ j)

theorem Split.unique (k : Key q F a D) (hw : w ∈ F) :
    Function.Injective fun j : Other S a I => w (s.r j) := by
  have f : Set.InjOn (fun j : Other S a I => w (s.r j)) ↑(univ : Finset (Other S a I)) :=
    card_image_iff.mp (by rw [s.labels k hw,k.size,card_univ,s.number])
  exact fun _ _ => f (mem_univ _) (mem_univ _)

/-- When a and the label at r(j) are merged, a second row is forced
    into j's class, even if the colours of all outsiders are arbitrary. -/
theorem Split.force (k : Key q F a D) (hw : w ∈ F) (j : Other S a I)
    {c : V → Fin q} (hc : Set.InjOn c ↑D) (e : c a = c (w (s.r j))) :
    ∃ z ∈ part a j.val S, ∀ x, c (z x) = c (w x) := by
  obtain ⟨z,hz,ne,eq⟩ := mate s.t.hidden (s.sub hw).1 c
  let l : Other S a I := ⟨places a z,s.foreign hw hz ne c eq
    (fun _ h => k.separates hw h c hc)⟩
  have p := s.at_gain (j:=l) (z:=z) (mem_filter.mpr ⟨hz,rfl⟩)
  have f : c (w (s.r l)) = c (w (s.r j)) :=
    (eq (s.r l)).symm.trans ((congrArg c p).trans e)
  have d : l = j := s.unique k hw (hc (s.label k hw l) (s.label k hw j) f)
  exact ⟨z,mem_filter.mpr ⟨hz,congrArg Subtype.val d⟩,eq⟩

theorem Split.key (u : Uniform F D) (n : D.card = q) : Key q F a D := by
  have o : a ∉ D := by
    obtain ⟨x,mx⟩ := diff_here s.fine.two
    intro ad
    have v := change_at mx (show a ∈ seen F x by rw [u x mx]; exact ad)
    obtain ⟨_,hi,_,hj,ne⟩ := one_lt_card.mp v
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    exact ne ((s.sub hw).2.trans (s.sub hz).2.symm)
  exact ⟨n,o,fun h h' _ hc => u.distinct h h' hc⟩

theorem Split.small_key (e : q = 2) (mx : Moves F x) : Key q F a (seen F x) := by
  have width' : (seen F x).card = q := by
    have h := width s.fine x
    have l := moves_iff.mp mx
    omega
  have few := s.cost
  rw [e] at few
  change F.card = 2 at few
  have sep : ∀ v ∈ F, ∀ w ∈ F, v x = w x → v = w := by
    have inj : Set.InjOn (fun w : X → V => w x) ↑F :=
      card_image_iff.mp (by change (seen F x).card = _; omega)
    exact fun _ h _ k => inj h k
  have o : a ∉ seen F x := by
    intro m
    obtain ⟨w,hw,e0⟩ := mem_seen.mp m
    have fixed' (z) (hz : z ∈ F) : z x = a :=
      (at_place ((s.sub hw).2.trans (s.sub hz).2.symm) x).mp e0
    obtain ⟨b,hb,ne⟩ := exists_mem_ne (moves_iff.mp mx) a
    obtain ⟨z,hz,rfl⟩ := mem_seen.mp hb
    exact ne (fixed' z hz)
  exact ⟨width',o,fun hw hz _ hc eq =>
    sep _ hz _ hw (hc (seen_mem hz x) (seen_mem hw x) (eq x))⟩

theorem Split.base (e : q = 2) : ∃ D : Finset V, D.card = q ∧ Uniform F D := by
  obtain ⟨x,mx⟩ := diff_here s.fine.two
  obtain ⟨w,hw⟩ := s.fine.ne
  have k := s.small_key e mx
  refine ⟨_,k.size,?_⟩
  intro y my
  exact (s.labels (s.small_key e my) hw).symm.trans (s.labels k hw)

end Rigidity
end Trays

#print axioms Trays.Rigidity.Split.fine
#print axioms Trays.Rigidity.Split.cost
#print axioms Trays.Rigidity.Split.sub
#print axioms Trays.Rigidity.Split.foreign
#print axioms Trays.Rigidity.Split.number
#print axioms Trays.Rigidity.Split.gains
#print axioms Trays.Rigidity.Split.gain
#print axioms Trays.Rigidity.Split.off
#print axioms Trays.Rigidity.Split.at_gain
#print axioms Trays.Rigidity.Split.other_size
#print axioms Trays.Rigidity.Split.onto
#print axioms Trays.Rigidity.Split.labels
#print axioms Trays.Rigidity.Split.label
#print axioms Trays.Rigidity.Split.unique
#print axioms Trays.Rigidity.Split.force
#print axioms Trays.Rigidity.Split.key
#print axioms Trays.Rigidity.Split.small_key
#print axioms Trays.Rigidity.Split.base
