import MarkedTarget
/-! Continuous maps of compact systems take comparison sets to comparison sets. Every preimage under a factor map also works. -/
namespace Chorus
noncomputable section
open Set Blue Joint Function Classical Topology TopologicalSpace
variable {X : Type*} [TopologicalSpace X] {T : X → X} {x : X} {K U V : Set X}
variable {Y : Type*} [TopologicalSpace Y] {S : Y → Y} {L : Set Y} {f : X → Y}

theorem down [CompactSpace X] [T2Space Y] (u : Continuous f)
    (p : Semiconj f T S) (h : carries T x K) : carries S (f x) (f '' K) := by
  refine ⟨(h.1.isCompact.image u).isClosed,h.2.1.image f,fun V o e => ?_⟩
  have j : K ⊆ f ⁻¹' V := fun y m => e (mem_image_of_mem _ m)
  apply (h.2.2 _ (o.preimage u) j).weaken
  rintro t ⟨a,b,d⟩
  refine ⟨a,by rw [←p.iterate_right t x];exact b,?_⟩
  rintro _ ⟨y,q,rfl⟩
  rw [←p.iterate_right t y]
  exact d _ q

theorem up [CompactSpace X] [T2Space Y] (u : Continuous f)
    (p : Semiconj f T S) (v : Surjective f) (h : carries S (f x) L) :
    carries T x (f ⁻¹' L) := by
  obtain ⟨b,w⟩ := h.2.1
  obtain ⟨l,rfl⟩ := v b
  refine ⟨h.1.preimage u,⟨l,w⟩,fun W o k => ?_⟩
  let V := (f '' Wᶜ)ᶜ
  have g : IsOpen V := (o.isClosed_compl.isCompact.image u).isClosed.isOpen_compl
  have a : L ⊆ V := by
    rintro _ b ⟨y,q,rfl⟩
    exact q (k b)
  have j {t : ℕ} (y : X) (m : S^[t] (f y) ∈ V) : T^[t] y ∈ W := by
    rw [←p.iterate_right t y] at m
    exact by_contra fun b => m (mem_image_of_mem _ b)
  apply (h.2.2 V g a).weaken
  rintro t ⟨z,r,d⟩
  exact ⟨z,j _ r,fun _ a => j _ (d _ a)⟩

theorem minimal_image (u : Continuous f) (p : Semiconj f T S)
    (v : Surjective f) (h : Minimal T) : Minimal S := by
  rintro z W o ⟨y,g⟩
  obtain ⟨w,rfl⟩ := v z
  obtain ⟨b,rfl⟩ := v y
  obtain ⟨n,l,m⟩ := h w _ (o.preimage u) ⟨b,g⟩
  exact ⟨n,l,by rw [←p.iterate_right n w];exact m⟩

def restrict {Z : Set X} (q : MapsTo T Z Z) : Z → Z := fun x => ⟨T x.val,q x.property⟩

variable {Z : Set X} (q : MapsTo T Z Z)
theorem restrict_cont (u : Continuous T) : Continuous (restrict q) :=
  (u.comp continuous_subtype_val).subtype_mk _

theorem subtype_map : Semiconj (@Subtype.val _ (fun x => x ∈ Z)) (restrict q) T :=
  fun _ => rfl

theorem restrict_carry (x : Z) (r : K ⊆ Z) (h : carries T x.val K) :
    carries (restrict q) x (Subtype.val ⁻¹' K) := by
  obtain ⟨z,b⟩ := h.2.1
  refine ⟨h.1.preimage continuous_subtype_val,⟨⟨z,r b⟩,b⟩,fun W o l => ?_⟩
  obtain ⟨V,a,rfl⟩ := isOpen_induced_iff.mp o
  have p : K ⊆ V := fun y m => l (show (⟨y,r m⟩ : Z) ∈ _ from m)
  apply (h.2.2 V a p).weaken
  rintro t ⟨u,v,d⟩
  have e (y : Z) (s : T^[t] y.val ∈ V) : (restrict q)^[t] y ∈ Subtype.val ⁻¹' V := by
    rw [mem_preimage,(subtype_map q).iterate_right]
    exact s
  exact ⟨u,e _ v,fun _ m => e _ (d _ m)⟩

end
end Chorus

#print axioms Chorus.down
#print axioms Chorus.up
#print axioms Chorus.minimal_image
#print axioms Chorus.restrict_cont
#print axioms Chorus.subtype_map
#print axioms Chorus.restrict_carry
