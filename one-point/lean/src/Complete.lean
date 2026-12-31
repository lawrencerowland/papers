import Coding
import Diagonal
import Mathlib.MeasureTheory.Constructions.Polish

/-!
Completeness under continuous reductions from Baire space.
Both the analyticity assertion and the failure of Borel
measurability use Mathlib's standard Polish space definitions.
Day zero is ignored in indicator words for sets of days.
-/
namespace Blue
noncomputable section
open Set Function Classical Topology MeasureTheory

def days (x : Word) := {i | 0 < i ∧ x i = true}
def DC := {x : Word | days x ∈ central}
def PR := {x : Word | Pointwise (days x)}
def inv (x : Word) : Word := fun i => !(x i)

def AnalyticComplete (D : Set Word) :=
  AnalyticSet D ∧ ∀ E : Set Baire, AnalyticSet E → ∃ f : Baire → Word,
    Continuous f ∧ ∀ x, f x ∈ D ↔ x ∈ E

theorem via_closed {E : Set Baire} (h : AnalyticSet E) :
    ∃ C : ClosedInput, IsClosed C ∧ project C = E := by
  rw [AnalyticSet] at h
  rcases h with rfl|⟨f,c,rfl⟩
  · exact ⟨∅,isClosed_empty,by ext; simp [project]⟩
  · refine ⟨{z | f z.2 = z.1},isClosed_eq (c.comp continuous_snd) continuous_fst,?_⟩
    rfl

theorem not_borel {D : Set Word} (h : AnalyticComplete D) : ¬ MeasurableSet D := by
  intro m
  have d : AnalyticSet Nodes.diagonal := by
    have p : Nodes.diagonal = Prod.fst '' Nodes.universalDiagonal := by
      ext x
      constructor
      · rintro ⟨y,b⟩
        exact ⟨(x,y),b,rfl⟩
      · rintro ⟨⟨u,v⟩,a,rfl⟩
        exact ⟨v,a⟩
    rw [p]
    exact Nodes.closed_diagonal.analyticSet.image_of_continuous continuous_fst
  obtain ⟨f,c,w⟩ := h.2 _ d
  have e : f ⁻¹' D = Nodes.diagonal := Set.ext w
  have p := c.measurable m
  rw [e] at p
  exact Nodes.no_complement (via_closed p.compl.analyticSet)

theorem repeat_measurable : MeasurableSet {p : Word × Word | Uniform p.2} := by
  have c : ∀ t : ℕ, Continuous (fun p : Word × Word => p.2 t) :=
    fun t => (continuous_apply t).comp continuous_snd
  simp only [Uniform,Often,imp_iff_not_or,setOf_forall,setOf_exists,setOf_and,setOf_or]
  refine MeasurableSet.iInter (fun k => MeasurableSet.iUnion (fun h =>
    MeasurableSet.iInter (fun a => MeasurableSet.iUnion (fun t =>
      (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        (MeasurableSet.iInter (fun i => (MeasurableSet.iInter (fun _ => MeasurableSet.const False)).union ?_)))))))
  exact (isClosed_eq (c (t+i)) (c i)).measurableSet

def witness : Set (Word × Word) :=
  {p | Uniform p.2 ∧ p.2 0 = true ∧ ∀ i : ℕ, 0 < i → p.2 i = true → p.1 i = true}

theorem witness_measurable : MeasurableSet witness := by
  have c : ∀ t : ℕ, Continuous (fun p : Word × Word => p.2 t) :=
    fun t => (continuous_apply t).comp continuous_snd
  have b : ∀ t : ℕ, Continuous (fun p : Word × Word => p.1 t) :=
    fun t => (continuous_apply t).comp continuous_fst
  rw [witness,setOf_and,setOf_and]
  refine repeat_measurable.inter ((isClosed_eq (c 0) continuous_const).measurableSet.inter ?_)
  simp only [imp_iff_not_or,setOf_forall,setOf_or]
  refine MeasurableSet.iInter (fun i => (MeasurableSet.iInter (fun _ => MeasurableSet.const False)).union
      (MeasurableSet.union ?_ (isClosed_eq (b i) continuous_const).measurableSet))
  exact (isClosed_eq (c i) (continuous_const (y:=true))).measurableSet.compl

theorem upper : AnalyticSet DC := by
  have p : DC = Prod.fst '' witness := by
    ext x
    change (days x ∈ central) ↔ _
    rw [binary]
    constructor
    · rintro ⟨w,h,a,b⟩
      exact ⟨(x,w),⟨h,a,fun i l z => (b i l z).2⟩,rfl⟩
    · rintro ⟨⟨y,w⟩,⟨h,a,b⟩,rfl⟩
      exact ⟨w,h,a,fun i l z => ⟨l,b i l z⟩⟩
  rw [p]
  exact witness_measurable.analyticSet.image_of_continuous continuous_fst

theorem reduction (E : Set Baire) (h : AnalyticSet E) :
    ∃ f : Baire → Word, Continuous f ∧
      (∀ x i, ¬2 ∣ i → f x i = true) ∧
      (∀ x, f x ∈ DC ↔ x ∈ E) ∧
      (∀ x ∈ E, ∃ S ∈ TestsAt 1, S ⊆ days (f x)) := by
  obtain ⟨Z,g⟩ := guards_exist
  obtain ⟨D,b⟩ := Scale.ample_exists g
  obtain ⟨C,o,rfl⟩ := via_closed h
  have eq : ∀ x, days (Nodes.code D Z C x) = D.encode Z (Nodes.graph C x) := by
    intro x
    ext i
    change (0 < i ∧ decide (_ ∈ _) = true) ↔ _
    rw [decide_eq_true_eq]
    exact ⟨fun u => u.2, fun u => ⟨u.1,u⟩⟩
  refine ⟨Nodes.code D Z C,Nodes.continuous_code _ _ _,
    fun x i l => decide_eq_true (D.easy _ _ _ l),?_,?_⟩
  · intro x
    change days _ ∈ central ↔ _
    rw [eq,D.exact_code g b]
    exact ⟨Nodes.clique_branch o,Nodes.branch_clique⟩
  · intro x u
    obtain ⟨J,j⟩ := Nodes.branch_clique u
    rw [eq]
    exact D.from_clique g b j

theorem central_complete : AnalyticComplete DC := by
  refine ⟨upper,fun E h => ?_⟩
  obtain ⟨f,c,_,e,_⟩ := reduction E h
  exact ⟨f,c,e⟩

theorem central_not_borel : ¬MeasurableSet DC := not_borel central_complete

theorem continuous_inv : Continuous inv := by
  have c : Continuous Bool.not := continuous_of_discreteTopology
  exact continuous_pi (fun i => c.comp (continuous_apply i))

theorem dual (x : Word) : x ∈ PR ↔ inv x ∉ DC := by
  change Pointwise _ ↔ ¬days _ ∈ central
  constructor
  · rintro p ⟨X,t,c,m,T,f,h,y,U,o,v,w⟩
    obtain ⟨i,⟨_,b⟩,l,u⟩ := @p X t c m T f h y U o v
    have a := (w i l u).2
    simp [inv,b] at a
  · intro p X t c m T f h y U o v
    by_contra! e
    apply p
    refine ⟨X,t,c,m,T,f,h,y,U,o,v,fun i a b => ⟨a,?_⟩⟩
    cases d : x i
    · simp [inv,d]
    · exact (e i ⟨a,d⟩ a b).elim

theorem pointwise_complete : AnalyticComplete PRᶜ := by
  have e : PRᶜ = inv ⁻¹' DC := by ext x; simp [dual]
  rw [e]
  refine ⟨upper.preimage continuous_inv,fun E h => ?_⟩
  obtain ⟨f,c,t⟩ := central_complete.2 _ h
  refine ⟨inv ∘ f,continuous_inv.comp c,fun x => ?_⟩
  have l : inv (inv (f x)) = f x := by ext i; simp [inv]
  rw [mem_preimage,comp_apply,l,t]

theorem pointwise_not_borel : ¬MeasurableSet PR :=
  fun m => not_borel pointwise_complete m.compl

end
end Blue

#print axioms Blue.via_closed
#print axioms Blue.not_borel
#print axioms Blue.repeat_measurable
#print axioms Blue.witness_measurable
#print axioms Blue.upper
#print axioms Blue.reduction
#print axioms Blue.central_complete
#print axioms Blue.central_not_borel
#print axioms Blue.continuous_inv
#print axioms Blue.dual
#print axioms Blue.pointwise_complete
#print axioms Blue.pointwise_not_borel
