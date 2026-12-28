import Steps
import Instruments

/- If the number of addresses is minimum and each stone's personal
   possibilities are exactly its responses after all finite button runs,
   the number of worlds must be at least q rounded up to an even number.
   The proof needs no assumption of reversible buttons. -/
open TheoremIV Bearer Equiv
open Finset
open scoped Classical BigOperators
namespace Trays
namespace Rigidity
variable {X V : Type*} {q : ℕ} {S F : Finset (X → V)} {D : Finset V}
  {a b : V} {I J : Set X} {x y : X} {w z : X → V}

theorem Shape.unfixed (p : Shape q S D)
    (room : ∀ w ∈ S, ∃ L : Finset V, L.card ≤ q ∧ ∀ x, w x ∈ L) :
    ∀ x, Moves S x := by
  have inside (w) (hw : w ∈ S) : (shows S D w).card = q ∧ ∀ x, w x ∈ shows S D w := by
    obtain ⟨L,n,m⟩ := room w hw
    have sub : shows S D w ⊆ L := by
      intro v hv
      obtain ⟨_,x,_,rfl⟩ := mem_filter.mp hv
      exact m x
    have eq := eq_of_subset_of_card_le sub (n.trans (p.used hw))
    exact ⟨le_antisymm ((card_le_card sub).trans n) (p.used hw),by rw [eq]; exact m⟩
  intro x
  by_contra fix
  obtain ⟨w,hw⟩ := p.t.ne
  have mx := (inside w hw).2 x
  have a := (mem_filter.mp mx).1
  obtain ⟨b,hb,out⟩ := Finset.not_subset.mp (show ¬D ⊆ shows S D w from by
    intro sub
    have h := card_le_card sub
    rw [p.n,(inside w hw).1] at h
    omega)
  have d : w x ≠ b := fun e => out (e ▸ mx)
  let z := twist S (w x) b w
  have hz : z ∈ S := (p.partner hw a hb d).1
  have z' := (inside z hz).2 x
  obtain ⟨_,y,my,eq⟩ := mem_filter.mp z'
  have zx : z x = w x := fixed fix hz hw
  have yb : w y = b := by
    have yy := eq.trans zx
    simpa only [z,twist,if_pos my,swap_apply_eq_iff,swap_apply_left] using yy
  exact out (mem_filter.mpr ⟨hb,y,my,yb⟩)

/-- With no fixed coordinates, raw label changes act on every response
    simultaneously. Every word can be reached, respecting or reversing
    the bipartition throughout. -/
theorem Shape.action (p : Shape q S D) (all : ∀ x, Moves S x)
    (f : Alternates S F D) (hw : w ∈ S) (hz : z ∈ S) :
    ∃ g : V → V, Function.Injective g ∧ g ∘ w = z ∧
      (∀ v ∈ S, g ∘ v ∈ S) ∧
      ((∀ v ∈ S, g ∘ v ∈ F ↔ v ∈ F) ∨ (∀ v ∈ S, g ∘ v ∈ F ↔ v ∉ F)) := by
  apply p.connected hw hz (fun r => ∃ g : V → V, Function.Injective g ∧ g ∘ w = r ∧
    (∀ v ∈ S, g ∘ v ∈ S) ∧
    ((∀ v ∈ S, g ∘ v ∈ F ↔ v ∈ F) ∨ (∀ v ∈ S, g ∘ v ∈ F ↔ v ∉ F)))
  · exact ⟨id,Function.injective_id,rfl,fun _ h => h,Or.inl (fun _ _ => Iff.rfl)⟩
  rintro u _ ⟨g,inj,e,m,k⟩ a ha b hb d
  have turn (v : X → V) : swap a b ∘ v = twist S a b v := by
    funext x
    simp [twist,all x]
  have assoc (v : X → V) : (swap a b ∘ g) ∘ v = swap a b ∘ (g ∘ v) := rfl
  refine ⟨swap a b ∘ g,(swap a b).injective.comp inj,?_,?_,?_⟩
  · exact (congrArg (fun r => swap a b ∘ r) e).trans (turn u)
  · intro v hv
    rw [assoc,turn]
    exact (p.partner (m v hv) ha hb d).1
  · rcases k with pos|neg
    · right
      intro v hv
      rw [assoc,turn,f _ (m v hv) a ha b hb d,pos v hv]
    · left
      intro v hv
      rw [assoc,turn,f _ (m v hv) a ha b hb d,neg v hv,not_not]

theorem even_of_flip (g : V → V) (inj : Function.Injective g)
    (m : ∀ v ∈ S, g ∘ v ∈ S)
    (k : ∀ v ∈ S, g ∘ v ∈ F ↔ v ∉ F) :
    2 * (S.filter fun v => v ∈ F).card = S.card := by
  let map := fun v : X → V => g ∘ v
  have one : Function.Injective map := fun _ _ h => funext fun x => inj (congrFun h x)
  let yes := S.filter fun v => v ∈ F
  let no := S.filter fun v => v ∉ F
  have l : yes.image map ⊆ no := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    obtain ⟨s,t⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨m _ s,fun h => ((k v s).mp h) t⟩
  have r : no.image map ⊆ yes := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    obtain ⟨s,t⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨m _ s,(k v s).mpr t⟩
  have size : yes.card = no.card :=
    le_antisymm ((card_image_of_injective _ one).symm.le.trans (card_le_card l))
      ((card_image_of_injective _ one).symm.le.trans (card_le_card r))
  have sum : yes.card + no.card = S.card := filter_card_add_filter_neg_card_eq_card _
  change 2 * yes.card = S.card
  omega

end Rigidity
namespace Protocol
open Rigidity Instruments
variable {q : ℕ} {D W A V : Type} [Fintype D] [Fintype W]
  {f : D → W → List A → V}

noncomputable def personal (f : D → W → List A → V) (i : D) :=
  univ.image (f i)

theorem personal_iff {i : D} {z : List A → V} :
    z ∈ personal f i ↔ Menu f i z := by
  simp [personal,Menu]

theorem labels {i : D} {w : W} (menu : ExactMenu f Replies) :
    ∀ x, f i w x ∈ (personal f i).image (fun z => z []) := by
  intro x
  have r : Replies (f i w) (After (f i w) x) := ⟨x,rfl⟩
  exact mem_image.mpr ⟨_,personal_iff.mpr ((menu i w _).mpr r),by simp [After]⟩

theorem personal_le (f : D → W → List A → V) (i : D) :
    (personal f i).card ≤ Fintype.card W := card_image_le.trans card_univ.le

theorem even_menu {L : Finset V} {S F : Finset (List A → V)}
    (menu : ExactMenu f Replies) (p : Shape q S L)
    (s : ∀ i w, f i w ∈ S) (u : ∀ x, Moves S x)
    (k : Alternates S F L)
    (i : D) (w v : W) (no : f i w ∉ F) (yes : f i v ∈ F) :
    ∃ n, (personal f i).card = 2 * n := by
  obtain ⟨g,inj,e,_,pos|neg⟩ := p.action u k (s i w) (s i v)
  · exact (no ((pos _ (s i w)).mp (by rw [e]; exact yes))).elim
  have inside (z) (hz : z ∈ personal f i) : z ∈ S := by
    obtain ⟨t,rfl⟩ := personal_iff.mp hz
    exact s i t
  have closed (z) (hz : z ∈ personal f i) : g ∘ z ∈ personal f i := by
    obtain ⟨x,rfl⟩ := (menu i w _).mp (personal_iff.mp hz)
    apply personal_iff.mpr
    apply (menu i v _).mpr
    refine ⟨x,?_⟩
    rw [←e]
    rfl
  exact ⟨_,(even_of_flip g inj closed (fun z hz => neg _ (inside _ hz))).symm⟩

/-- At the smallest possible population the number of settings in the
    cyclic example is sharp. ExactMenu refers to the raw responses. -/
theorem worlds [Nonempty D] (hq : 2 ≤ q)
    (here : W) (pass : Pass q f here) (fail : Fail f here)
    (menu : ExactMenu f Replies) (cost : 2 * Fintype.card D = (q+1).factorial) :
    2 * ((q+1)/2) ≤ Fintype.card W := by
  have size (v : W) : 2 * (catalogue f v).card = (q+1).factorial := by
    obtain ⟨lo,hi⟩ := modal_bound (by omega) pass fail v
    omega
  have absent (z : List A → V) (hz : z ∈ catalogue f here) :
      ∃ v, z ∉ catalogue f v := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    by_contra! k
    apply fail i here
    apply (recurs_iff ..).mpr
    intro v
    obtain ⟨j,_,e⟩ := mem_image.mp (k v)
    exact ⟨j,e⟩
  obtain ⟨S,t,union,cover⟩ := possible (catalogue f) here hq
    (univ_nonempty.image _) (passage pass) absent (size here)
  obtain ⟨L,p⟩ := shaped t hq
  have sub (v) : catalogue f v ⊆ S := fun _ h => (union _).mpr ⟨v,h⟩
  have point (i) (v) : f i v ∈ S := sub v (mem_image_of_mem _ (mem_univ i))
  have enough (i : D) (v : W) : q ≤ (personal f i).card := by
    have reach : shows S L (f i v) ⊆ (personal f i).image (fun z => z []) := by
      intro b hb
      obtain ⟨_,x,_,rfl⟩ := mem_filter.mp hb
      exact labels menu x
    exact (p.used (point i v)).trans ((card_le_card reach).trans card_image_le)
  by_cases many : q < Fintype.card W
  · omega
  have all : ∀ x, Moves S x := by
    apply p.unfixed
    intro z hz
    obtain ⟨v,hv⟩ := (union z).mp hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact ⟨_,card_image_le.trans ((personal_le f i).trans (le_of_not_gt many)),labels menu⟩
  obtain ⟨i⟩ := (inferInstance : Nonempty D)
  obtain ⟨v,no⟩ := absent _ (mem_image_of_mem _ (mem_univ i))
  have both := p.flips (sub v) (cover v) (size v)
  obtain ⟨n,h⟩ := even_menu menu p point all both i here v no (mem_image_of_mem _ (mem_univ i))
  have bound := enough i here
  have limit := personal_le f i
  omega

end Protocol
end Trays

#print axioms Trays.Rigidity.Shape.unfixed
#print axioms Trays.Rigidity.Shape.action
#print axioms Trays.Rigidity.even_of_flip
#print axioms Trays.Protocol.personal_iff
#print axioms Trays.Protocol.labels
#print axioms Trays.Protocol.personal_le
#print axioms Trays.Protocol.even_menu
#print axioms Trays.Protocol.worlds
