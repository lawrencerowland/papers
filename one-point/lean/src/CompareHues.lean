import CopyHue
import LensLamp
import AllCarried
/-! All reference words with a chosen initial colour belong to the same system. Their initial colours recover the parameters. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]

def copyOf (A : Bank) (s : Word) (z g : Hue) : Reel :=
  fun i => turn 0 (g-z) (reel (lit A s z) i)

theorem copy_inside (A : Bank) (s : Word) (z g : Hue) : copyOf A s z g ∈ hull := by
  apply mem_closure_iff.mpr
  intro V o v
  obtain ⟨k,b⟩ := precision o v
  obtain ⟨t,_,_,_,_,_,w⟩ := (repeats_hue stock (lit A s z) (g-z) k).late 0
  refine ⟨_,b ?_,⟨t,rfl⟩⟩
  intro i h
  dsimp only
  rw [shift]
  exact w i (h.trans (grows _))

def friend (A : Bank) (s : Word) (z g : Hue) : State :=
  ⟨_,copy_inside A s z g⟩

theorem bright (A : Bank) (s : Word) (z g : Hue) : friend A s z g ∈ lamp := by
  change clear (copyOf A s z g 0)
  simp [copyOf,clear,turn,at_zero,lit]

theorem reads_back (A : Bank) (s : Word) (z g : Hue) : display (friend A s z g) = g := by
  change (copyOf A s z g 0).2.2 = _
  simp only [copyOf,turn,at_zero,lit]
  abel

theorem home_colour (A : Bank) (s : Word) (z : Hue) : Continuous (friend A s z) := by
  have c : Continuous (copyOf A s z) :=
    continuous_pi fun _ => continuous_const.prod_mk
      (continuous_const.prod_mk (continuous_const.add (continuous_id.sub continuous_const)))
  exact c.subtype_mk _

theorem compact_challenge (i : ℕ) : IsCompact (challenge i) := by
  rw [challenge]
  split
  · split
    · exact isCompact_empty
    · exact (finite_range _).isCompact
  · exact (clopen _).1.isCompact

theorem fit_mono {x y : Reel} (s : fit k x y) (d : m ≤ k) : fit m x y :=
  fun i u => low_view (s i (u.trans_le d)) d

theorem fit_join {x y z : Reel} (h : fit k x y) (b : fit k y z) : fit k x z :=
  fun i u => (h i u).trans (b i u)

theorem precision_all {K V : Set State} (q : IsCompact K) (o : IsOpen V) (e : K ⊆ V) :
    ∃ k, ∀ y ∈ K, ∀ x : State, fit k x.val y.val → x ∈ V := by
  obtain ⟨D,b,rfl⟩ := isOpen_induced_iff.mp o
  have l (y : K) : ∃ k, patch k y.val.val ⊆ D := precision b (e y.property)
  choose r w using l
  let F := fun y : K => (fun x : State => x.val) ⁻¹' (patch (r y) y.val.val)
  obtain ⟨J,h⟩ := q.elim_finite_subcover F
    (fun _ => (finite_view _ _).2.preimage continuous_subtype_val)
    (fun x f => mem_iUnion.mpr ⟨⟨x,f⟩,fun _ _ => rfl⟩)
  refine ⟨J.sup r,fun y v x t => ?_⟩
  obtain ⟨z,g,a⟩ := mem_iUnion₂.mp (h v)
  exact w z (fit_join (fit_mono t (Finset.le_sup (f:=r) g)) a)

end
end Lens

#print axioms Lens.copy_inside
#print axioms Lens.bright
#print axioms Lens.reads_back
#print axioms Lens.home_colour
#print axioms Lens.compact_challenge
#print axioms Lens.fit_mono
#print axioms Lens.fit_join
#print axioms Lens.precision_all
