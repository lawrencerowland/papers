import Free

/- The finite-individuals question in §4.1 of C. Benzmüller,
   "Demodalising Gödel's God?" (2026), doi:10.1007/s11787-026-00432-7.
   Independent Lean reconstruction of the relevant definitions in BaseDefs.thy
   and GoedelAx1Gen.thy (arXiv:2608.07578v4), with their Gödel numbering.
   Earlier solution of both cases: E. Meydanoğlu, Mixed Cardinalities
   in Gödel's Theorem IV (Zenodo 24946228 and 25065103). Our Lean
   reconstruction is a replication.
   Properties range over the full function type. See point_essence below.
   All postulates are hypotheses. No finite bound on worlds is assumed. -/

namespace TheoremIV

abbrev Property (D W : Type) := D → W → Prop

structure Model (D W : Type) where
  R : W → W → Prop
  E : Property D W
  P : Property D W → W → Prop

variable {D W : Type} (M : Model D W)

def Entails (X Y : Property D W) (w : W) :=
  ∀ v, M.R w v → ∀ x, M.E x v → X x v → Y x v

def G (x : D) (w : W) := ∀ X, M.P X w → X x w

def Ess (X : Property D W) (x : D) (w : W) :=
  X x w ∧ ∀ Y : Property D W, Y x w → Entails M X Y w

def NE (x : D) (w : W) :=
  ∀ X, Ess M X x w → ∀ v, M.R w v → ∃ y, M.E y v ∧ X y v

def Ax1 := ∀ w X Y, M.P X w → M.P Y w → M.P (fun x v => X x v ∧ Y x v) w
def Ax2a := ∀ w X, ¬ M.P X w ↔ M.P (fun x v => ¬ X x v) w
def Ax2b := ∀ w X, M.P X w → ∀ v, M.R w v → M.P X v
def Ax3 := ∀ w, M.P (NE M) w
def Ax4 := ∀ w X Y, M.P X w → Entails M X Y w → M.P Y w
def B := ∀ w v, M.R w v → M.R v w

def Th4 (w : W) := ∃ v, M.R w v ∧ ∃ x, M.E x v ∧ G M x v

-- If a positive property had no possible instance it would entail its negation.
theorem possible (a2 : Ax2a M) (a4 : Ax4 M) (w : W) (X : Property D W)
    (pos : M.P X w) : ∃ v, M.R w v ∧ ∃ x, M.E x v ∧ X x v := by
  apply Classical.byContradiction
  intro h
  apply ((a2 w X).mpr _) pos
  exact a4 w X _ pos fun v r x e hx _ => h ⟨v,r,x,e,hx⟩

-- Semantic step. The property is true at one individual-world pair.
-- The witness names the evaluation world. This is NOT a claim of a
-- nominal-free derivation in a restricted modal object language.
def point (x : D) (w : W) : Property D W := fun y v => y = x ∧ v = w

theorem point_essence (x : D) (w : W) : Ess M (point x w) x w := by
  refine ⟨⟨rfl,rfl⟩, ?_⟩
  rintro Y hy v _ y _ ⟨rfl,rfl⟩
  exact hy

theorem ne_iff (x : D) (w : W) :
    NE M x w ↔ ∀ v, M.R w v → v = w ∧ M.E x v := by
  constructor
  · intro h v r
    obtain ⟨y,e,eq,ev⟩ := h _ (point_essence M x w) v r
    exact ⟨ev,eq ▸ e⟩
  · intro h X ess v r
    obtain ⟨e,hx⟩ := h v r
    exact ⟨x,hx,e.symm ▸ ess.1⟩

-- With symmetry, the relation is exactly identity even for infinite D.
theorem identity_frame (a2 : Ax2a M) (a3 : Ax3 M) (a4 : Ax4 M)
    (sym : B M) (w v : W) : M.R w v ↔ w = v := by
  obtain ⟨u,r,x,_,h⟩ := possible M a2 a4 w _ (a3 w)
  have e := ((ne_iff M x u).mp h w (sym w u r)).1
  subst u
  exact ⟨fun s => ((ne_iff M x w).mp h v s).1.symm, fun s => s ▸ r⟩

-- Binary conjunction suffices to rule out finitely many failures.
-- At a fixed world, choose one missed positive property per listed individual.
theorem exclude (a1 : Ax1 M) (w : W) (seed : Property D W) (hs : M.P seed w)
    (l : List D) (fail : ∀ x, x ∈ l → ¬ G M x w) :
    ∃ Y, M.P Y w ∧ ∀ x, x ∈ l → ¬ Y x w := by
  induction l with
  | nil => exact ⟨seed,hs,by simp⟩
  | cons x l ih =>
    obtain ⟨Y,hy,bad⟩ := ih fun y mem => fail y (List.mem_cons_of_mem _ mem)
    have missed : ∃ X, M.P X w ∧ ¬ X x w := by
      apply Classical.byContradiction
      intro no
      exact fail x (List.mem_cons_self _ _) fun X p =>
        Classical.byContradiction fun n => no ⟨X,p,n⟩
    obtain ⟨X,hx,nx⟩ := missed
    refine ⟨_,a1 w X Y hx hy,?_⟩
    intro y mem h
    rcases List.mem_cons.mp mem with e | t
    · subst y
      exact nx h.1
    · exact bad y t h.2

-- Even finiteness of each local population is enough. In the chosen
-- world the NE witness ensures that every possible instance is local.
def LocallyFinite := ∀ w, ∃ l : List D, ∀ x, M.E x w → x ∈ l

theorem finite_local (a1 : Ax1 M) (a2 : Ax2a M) (a3 : Ax3 M) (a4 : Ax4 M)
    (fin : LocallyFinite M) (w : W) : Th4 M w := by
  obtain ⟨v,r,x,_,ne⟩ := possible M a2 a4 w _ (a3 w)
  refine ⟨v,r,?_⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨l,cover⟩ := fin v
  letI := Classical.propDecidable
  let people := l.filter (fun y => decide (M.E y v))
  have hp (y : D) : y ∈ people ↔ M.E y v := by
    simp only [people, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right,fun e => ⟨cover y e,e⟩⟩
  obtain ⟨Y,p,bad⟩ := exclude M a1 v _ (a3 v) people
    fun y mem g => no ⟨y,(hp y).mp mem,g⟩
  obtain ⟨u,vu,y,ey,hy⟩ := possible M a2 a4 v Y p
  have e := ((ne_iff M x v).mp ne u vu).1
  subst u
  exact bad y ((hp y).mpr ey) hy

theorem finite_individuals (a1 : Ax1 M) (a2 : Ax2a M) (a3 : Ax3 M) (a4 : Ax4 M)
    (fin : ∃ l : List D, ∀ x : D, x ∈ l) (w : W) : Th4 M w := by
  obtain ⟨l,hl⟩ := fin
  exact finite_local M a1 a2 a3 a4 (fun _ => ⟨l,fun x _ => hl x⟩) w

-- Non-vacuity. Infinitely many worlds with identity accessibility.
def isolated : Model Unit Nat where
  R w v := w = v
  E _ _ := True
  P X w := X () w

theorem consistent_example :
    Ax1 isolated ∧ Ax2a isolated ∧ Ax2b isolated ∧ Ax3 isolated ∧
    Ax4 isolated ∧ B isolated ∧ LocallyFinite isolated ∧ ∀ w, Th4 isolated w := by
  refine ⟨fun _ _ _ p q => ⟨p,q⟩, fun _ _ => Iff.rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w X h v e
    exact (show w = v from e) ▸ h
  · exact fun w => (ne_iff isolated () w).mpr fun _ r => ⟨Eq.symm r,trivial⟩
  · exact fun w _ _ p h => h w rfl () trivial p
  · exact fun _ _ r => Eq.symm r
  · exact fun _ => ⟨[()],fun x _ => by cases x; simp⟩
  · exact fun w => ⟨w,rfl,(),trivial,fun _ p => p⟩

-- Keep precisely the weaker axioms invoked in the published finite proof.
-- One individual exists everywhere. All worlds see one another. Positivity
-- means truth on a large set of WORLDS in a free ultrafilter on Nat.
open Possibility

def moving (U : Free) : Model Unit Nat where
  R _ _ := True
  E _ _ := True
  P X _ := U.large (fun i => X () i)

theorem no_G (U : Free) (w : Nat) (x : Unit) : ¬ G (moving U) x w := by
  intro h
  exact Nat.not_succ_le_self w (h (fun _ i => w+1 ≤ i) (U.tail (w+1)))

theorem negative (U : Free) :
    Ax1 (moving U) ∧ Ax2a (moving U) ∧ Ax2b (moving U) ∧ Ax4 (moving U) ∧
    B (moving U) ∧ LocallyFinite (moving U) ∧ ¬ Ax3 (moving U) ∧
    ∀ w, ¬ Th4 (moving U) w := by
  refine ⟨fun _ _ _ p q => U.meet p q, fun _ X => (U.neg (X ())).symm,
    fun _ _ p _ _ => p, ?_, fun _ _ _ => trivial, ?_, ?_, ?_⟩
  · exact fun _ _ _ p h => U.up p fun i => h i trivial () trivial
  · exact fun _ => ⟨[()],fun x _ => by cases x; simp⟩
  · intro a3
    have ax2 : Ax2a (moving U) := fun _ X => (U.neg (X ())).symm
    have ax4 : Ax4 (moving U) := fun _ _ _ p h => U.up p fun i => h i trivial () trivial
    have e := (identity_frame (moving U) ax2 a3 ax4 (fun _ _ _ => trivial) 0 1).mp trivial
    exact Nat.zero_ne_one e
  · rintro _ ⟨v,_,x,_,g⟩
    exact no_G U v x g

theorem counterexample :
    ∃ N : Model Unit Nat, Ax1 N ∧ Ax2a N ∧ Ax2b N ∧ Ax4 N ∧ B N ∧
    LocallyFinite N ∧ ¬ Ax3 N ∧ ∀ w, ¬ Th4 N w := by
  obtain ⟨U⟩ := free_exists
  exact ⟨moving U,negative U⟩

end TheoremIV

#print axioms TheoremIV.ne_iff
#print axioms TheoremIV.identity_frame
#print axioms TheoremIV.finite_local
#print axioms TheoremIV.finite_individuals
#print axioms TheoremIV.consistent_example
#print axioms TheoremIV.counterexample
