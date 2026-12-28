import DynamicalSystems

/- The negative answer uses the very same minimal binary
   system for every countable family. We can even insist
   that the starting point belongs to the open set. -/
open Set Function
namespace ThickTimes

variable {n m k l b t i j r s u v p q a d : ℕ}
variable {X Y Z : Word} {c : Bool}
variable {A S B H J : Set ℕ}
open TopologicalSpace Topology
variable {F : Set (Set ℕ)}

def Robust (F : Set (Set ℕ)) :=
  ∀ S, DynamicallySyndetic S → ∃ B ∈ F, Syndetic (S ∩ B)

def Represents (A : Set ℕ) (F : Set (Set ℕ)) :=
  Robust F ∧ ∃ f : Set ℕ → Set ℕ, (∀ B ∈ F, Thick (f B)) ∧ A = ⋃ B ∈ F, B ∩ f B

def permitted (A : Set ℕ) (F : Set (Set ℕ)) :=
  ∀ B ∈ F, ∃ H, Thick H ∧ B ∩ H ⊆ A

theorem many_points (e : F.Countable) (p : permitted target F) :
    Dense {x : Point | ∀ B ∈ F, ¬ Syndetic (support x.val ∩ B)} := by
  letI := e.to_subtype
  let W := fun v : ↥F × ℕ => gap v.1.val v.2
  have y : ∀ v, Dense (W v) := by
    intro v
    obtain ⟨H,a,w⟩ := p _ v.1.property
    exact gap_dense a w _
  refine (dense_iInter_of_isOpen (fun v => gap_open _ _) y).mono ?_
  intro x h B b
  exact fails x (fun k => mem_iInter.mp h (⟨B,b⟩,k))

theorem force_one : (step '' oneᶜ)ᶜ.Nonempty := by
  by_contra v
  have b : ∀ y, ∃ x, x ∉ one ∧ step x = y := by
    intro y
    by_contra a
    exact v ⟨y,a⟩
  have d : ∀ k, ∃ x : Point, ∀ j < k, x.val j = false := by
    intro k
    induction k with
    | zero => exact ⟨⟨limitWord,limit_ok⟩,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      obtain ⟨y,h⟩ := ih
      obtain ⟨x,e,rfl⟩ := b y
      refine ⟨x,fun j p => ?_⟩
      cases j with
      | zero =>
        change ¬x.val 0 = true at e
        cases z : x.val 0
        · rfl
        exact (e z).elim
      | succ j =>
        change x.val (j+1) = _
        rw [Nat.add_comm]
        exact h j (by omega)
  obtain ⟨x,h⟩ := d (rangeLen 0)
  obtain ⟨u,_,l,w⟩ := aligned x.property 0 0 true
  have p := w 0 (pos 0)
  have r := pos 0
  simp only [Nat.add_zero,Nat.zero_add,flip,if_true,block,Bool.not_false] at p
  exact Bool.false_ne_true ((h u (by omega)).symm.trans p)

theorem shared_counter (e : F.Countable) (p : permitted target F) :
    ∃ x ∈ one, ∀ B ∈ F, ¬Syndetic (visits step x one ∩ B) := by
  have o := (one_open.isClosed_compl.isCompact.image step_cont).isClosed.isOpen_compl
  obtain ⟨y,w,h⟩ := dense_iff_inter_open.mp (many_points e p) _ o force_one
  obtain ⟨x,l⟩ := onto y
  have a : visits step x one = support y.val := by
    ext j
    change ((step^[j+1] x).val 0 = true) ↔ y.val j = true
    rw [iterate_succ_apply,l,evaluation,read,Nat.add_zero]
  exact ⟨x,by_contra fun q => w ⟨x,q,l⟩,by rwa [a]⟩

theorem no_list (e : F.Countable) (p : permitted target F) : ¬Robust F := by
  intro h
  obtain ⟨x,_,w⟩ := shared_counter e p
  have g : DynamicallySyndetic (visits step x one) :=
    ⟨Point,inferInstance,inferInstance,inferInstance,step,step_cont,every_orbit,
      x,one,one_open,one_exists,Subset.refl _⟩
  obtain ⟨B,b,y⟩ := h _ g
  exact w B b y

theorem included (p : Represents A F) : permitted A F := by
  obtain ⟨_,f,h,e⟩ := p
  exact fun B b => ⟨f B,h B b,by rw [e];exact fun _ v => mem_iUnion₂.mpr ⟨B,b,v⟩⟩

theorem question_7_3 :
    ∃ A : Set ℕ, DynamicallyThick A ∧ ¬∃ F : Set (Set ℕ), F.Countable ∧ Represents A F := by
  refine ⟨target,thick_target,?_⟩
  rintro ⟨F,e,p⟩
  exact no_list e (included p) p.1

end ThickTimes

/- Can this same example defeat the suggested compact variant?
   It cannot. If a recurrent set of hits meets the target with
   unbounded gaps, all its hits lie in one point of the system. -/
open Set Function
namespace ThickTimes

variable {n m k l b t i j r s u v p q a d : ℕ}
variable {X Y Z : Word} {c : Bool}
variable {A S B H J : Set ℕ}
open TopologicalSpace Topology

theorem empty_runs (p : ¬Syndetic A) : Thick Aᶜ := by
  unfold Syndetic at p
  push_neg at p
  intro k
  obtain ⟨t,u⟩ := p k
  exact ⟨t,fun j b => u _ (by omega) (by omega)⟩

theorem prefix_covered (p : Repeats S) (h : ¬Syndetic (S ∩ target)) (k : ℕ) :
    ∃ x : Point, ∀ j < k, j ∈ S → x.val j = true := by
  obtain ⟨b,v⟩ := eventually_in_language k
  obtain ⟨d,c⟩ := p.2 k
  obtain ⟨u,e,g⟩ := segment (empty_runs h) (d+k) b
  obtain ⟨t,w,l,z⟩ := c u
  obtain ⟨r,m⟩ := v t (by omega)
  refine ⟨⟨read limitWord r,advance limit_ok r⟩,fun j a y => ?_⟩
  change limitWord (r+j) = true
  rw [←m j a]
  have s : t+j ∉ S ∩ target := by
    have t0 := g (t-u+j) (by omega)
    rwa [show u+(t-u+j)=t+j by omega] at t0
  cases y0 : mask (t+j)
  · exact (s ⟨z j a y,y0⟩).elim
  rfl

theorem covered (p : Repeats S) (h : ¬Syndetic (S ∩ target)) :
    ∃ x : Point, S ⊆ support x.val := by
  let W := fun j : ↥S => {x : Point | x.val j.val = true}
  have z : ∀ j, IsClosed (W j) := by
    intro j
    have c : Continuous (fun x : Point => x.val j.val) :=
      (continuous_apply _).comp continuous_subtype_val
    exact (isClosed_discrete {true}).preimage c
  have n : ∀ f : Finset ↥S, (univ ∩ ⋂ j ∈ f, W j).Nonempty := by
    intro f
    obtain ⟨x,w⟩ := prefix_covered p h (f.sup Subtype.val + 1)
    refine ⟨x,mem_univ _,mem_iInter₂.mpr fun j d => w j.val ?_ j.property⟩
    exact Nat.lt_succ_of_le (Finset.le_sup (f:=Subtype.val) d)
  obtain ⟨x,_,b⟩ := isCompact_univ.inter_iInter_nonempty W z n
  exact ⟨x,fun j c => mem_iInter.mp b (⟨j,c⟩ : ↥S)⟩

end ThickTimes

/- A continuous map on binary sequences produces the thick
   set from its partner. The family of indicators is compact.
   This is a positive statement for the example alone. -/
open Set Function
namespace ThickTimes

variable {n m k l b t i j r s u v p q a d : ℕ}
variable {X Y Z : Word} {c : Bool}
variable {A S B H J : Set ℕ}
open TopologicalSpace Topology

def augment (X : Word) : Word := fun i => if mask i then X i else true

def patch (X : Word) : Word := fun i => if mask i then !(X i) else true

def blank : Word := fun _ => false

def book : Set Word := augment '' insert blank language

theorem aug_cont : Continuous augment := by
  apply continuous_pi
  intro i
  unfold augment
  cases mask i
  · exact continuous_const
  exact continuous_apply i

theorem patch_cont : Continuous patch := by
  apply continuous_pi
  intro i
  unfold patch
  cases mask i
  · exact continuous_const
  exact (continuous_of_discreteTopology (f:=fun b : Bool => !b)).comp (continuous_apply i)

theorem compact_book : IsCompact book :=
  (closed_language.isCompact.insert blank).image aug_cont

theorem augmented (X : Word) : support (augment X) = target ∪ support X := by
  ext i
  cases h : mask i <;> simp [support,augment,target,h]

theorem empty_start : support (augment blank) = target := by
  rw [augmented]
  ext i
  simp [support,blank]

theorem blank_in : augment blank ∈ book :=
  mem_image_of_mem _ (mem_insert _ _)

theorem up (h : Syndetic S) (v : S ⊆ B) : Syndetic B := by
  obtain ⟨k,a⟩ := h
  refine ⟨k,fun n => ?_⟩
  obtain ⟨i,g,l,t⟩ := a n
  exact ⟨i,g,l,v t⟩

theorem book_robust : Robust (support '' book) := by
  rintro S ⟨E,top,c,_metr,T,y,a,x,U,u,v,w⟩
  have p := visits_repeat a y x u v
  by_cases h : Syndetic (visits T x U ∩ target)
  · exact ⟨_,mem_image_of_mem _ blank_in,by rw [empty_start];exact up h (fun i g => ⟨w g.1,g.2⟩)⟩
  obtain ⟨z,b⟩ := covered p h
  have e : augment z.val ∈ book :=
    mem_image_of_mem _ (mem_insert_of_mem _ z.property)
  exact ⟨_,mem_image_of_mem _ e,
    up p.1 (fun i g => ⟨w g,by rw [augmented];exact Or.inr (b g)⟩)⟩

theorem thick_patch (a : X ∈ book) : Thick (support (patch X)) := by
  obtain ⟨Y,p,rfl⟩ := a
  intro k
  rcases p with rfl|p
  · exact ⟨0,fun j _ => by cases h : mask (0+j) <;> simp [support,patch,augment,blank,h]⟩
  obtain ⟨u,_,f⟩ := opposite p k
  refine ⟨start k+u,fun j h => ?_⟩
  have e := f j (h.trans (lengthens k))
  cases y : Y (start k+u+j) <;> simp [support,patch,augment,e,y]

theorem covering (X : Word) :
    support (augment X) ∩ support (patch (augment X)) = target := by
  ext i
  cases h : mask i <;> cases l : X i <;> simp [support,patch,augment,target,h,l]

def CompactDescription (A : Set ℕ) :=
  ∃ (C : Set Word) (f : Word → Word), IsCompact C ∧ Continuous f ∧ Robust (support '' C) ∧
    (∀ X ∈ C, Thick (support (f X))) ∧ A = ⋃ X ∈ C, support X ∩ support (f X)

theorem compact_description : CompactDescription target := by
  refine ⟨book,patch,compact_book,patch_cont,book_robust,fun _ x => thick_patch x,?_⟩
  apply Subset.antisymm
  · intro n h
    exact mem_iUnion₂.mpr ⟨_,blank_in,by rwa [covering]⟩
  intro n h
  obtain ⟨_,⟨X,_,rfl⟩,u⟩ := mem_iUnion₂.mp h
  rwa [covering] at u

end ThickTimes

#print axioms ThickTimes.many_points
#print axioms ThickTimes.force_one
#print axioms ThickTimes.shared_counter
#print axioms ThickTimes.no_list
#print axioms ThickTimes.included
#print axioms ThickTimes.question_7_3
#print axioms ThickTimes.empty_runs
#print axioms ThickTimes.prefix_covered
#print axioms ThickTimes.covered
#print axioms ThickTimes.aug_cont
#print axioms ThickTimes.patch_cont
#print axioms ThickTimes.compact_book
#print axioms ThickTimes.augmented
#print axioms ThickTimes.empty_start
#print axioms ThickTimes.blank_in
#print axioms ThickTimes.up
#print axioms ThickTimes.book_robust
#print axioms ThickTimes.thick_patch
#print axioms ThickTimes.covering
#print axioms ThickTimes.compact_description
