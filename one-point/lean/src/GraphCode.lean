import NoTimetable

/-! Countable graphs inside sets containing return times.
We consult only entries G i j with i < j, reading an undirected graph
via its strict upper triangle. Every odd number belongs to the code.
-/
namespace Blue
noncomputable section
open Label Classical Set

abbrev Graph := ℕ → ℕ → Bool
def Clique (G : Graph) (J : Set ℕ) :=
  Unbounded J ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → G i j = true
def HasClique (G : Graph) := ∃ J, Clique G J

namespace Scale
variable (D : Scale) {Z : PairSeq} {G H : Graph} {J : Set ℕ} {s : Word} {t k i j r : ℕ}

def encode (D : Scale) (Z : PairSeq) (G : Graph) : Set ℕ :=
  {t | 0 < t ∧ ∀ k, D.level k t → Z k true t = true ∧
    ∀ i < k, G i k = false → Z i false t = true}

def accept (D : Scale) (Z : PairSeq) (s : Word) (t : ℕ) :=
  ∀ k, D.level k t → s k = true ∧ ∀ i ≤ k, Z i (s i) t = true

def light (D : Scale) (Z : PairSeq) (s : Word) : Word :=
  fun t => decide (D.accept Z s t)

theorem easy (Z : PairSeq) (G : Graph) (t : ℕ) (a : ¬ 2 ∣ t) : t ∈ D.encode Z G := by
  exact ⟨by omega,fun k h => (a (Nat.dvd_trans (D.even k) h.1)).elim⟩

theorem local_code (Z : PairSeq) (eq : ∀ i j, i < j → j ≤ t → G i j = H i j) :
    t ∈ D.encode Z G ↔ t ∈ D.encode Z H := by
  have p : ∀ k, 0 < t → D.level k t → k ≤ t :=
    fun k u b => (D.strict.id_le k).trans (Nat.le_of_dvd u b.1)
  constructor
  · rintro ⟨z,w⟩
    exact ⟨z,fun k l => ⟨(w k l).1,fun i a d =>
      (w k l).2 i a ((eq i k a (p k z l)).trans d)⟩⟩
  · rintro ⟨z,w⟩
    exact ⟨z,fun k l => ⟨(w k l).1,fun i a d =>
      (w k l).2 i a ((eq i k a (p k z l)).symm.trans d)⟩⟩

theorem monotone_code (Z : PairSeq)
    (h : ∀ i j, i < j → G i j = true → H i j = true) :
    D.encode Z G ⊆ D.encode Z H := by
  rintro t ⟨z,w⟩
  refine ⟨z,fun k l => ⟨(w k l).1,fun i a d => (w k l).2 i a ?_⟩⟩
  cases e : G i k
  · rfl
  · exact (h i k a e).symm.trans d

theorem light_start (Z : PairSeq) (s : Word) : D.light Z s 0 = true := by
  exact decide_eq_true (show D.accept Z s 0 from fun _ h => (h.2 (Nat.dvd_zero _)).elim)

theorem light_fast (Z : PairSeq) (s : Word) : Fast 1 (D.light Z s) := by
  intro a
  have one (t : ℕ) (o : ¬2 ∣ t) : D.light Z s t = true :=
    decide_eq_true (show D.accept Z s t from fun k p => (o (Nat.dvd_trans (D.even k) p.1)).elim)
  by_cases u : 2 ∣ a
  · exact ⟨a+1,by omega,le_rfl,one _ (fun z => (by decide : ¬2 ∣ 1)
      ((Nat.dvd_add_right u).mp z))⟩
  · exact ⟨a,le_rfl,by omega,one a u⟩

theorem repeat_light (g : Guards Z) (ks : s k = true) (h : D.level k r)
    (v : Same Z s (k+1) (D.p k) r) (p : t < D.p k) :
    D.light Z s (r+t) = D.light Z s t := by
  by_cases pos : t = 0
  · subst t
    rw [Nat.add_zero,D.light_start]
    apply decide_eq_true
    intro i l
    rw [D.unique l h]
    refine ⟨ks,fun i l' => ?_⟩
    simpa only [Nat.add_zero,g.starts] using v i (Nat.lt_succ_of_le l') 0 (D.positive _)
  have eq : ∀ i, D.level i (r+t) ↔ D.level i t := by
    intro i
    by_cases l : i < k
    · exact D.level_shift l h.1
    · have q : k ≤ i := le_of_not_gt l
      refine iff_of_false (fun f => ?_) (fun f => l (D.under f p))
      have z := Nat.dvd_trans (D.divides q) f.1
      exact (not_le_of_gt p) (Nat.le_of_dvd (Nat.pos_of_ne_zero pos)
        ((Nat.dvd_add_right h.1).mp z))
  have test : ∀ i, D.level i t → ∀ j ≤ i, Z j (s j) (r+t) = Z j (s j) t := by
    intro i f j a
    have := D.under f p
    exact v j (by omega) t p
  apply Bool.eq_iff_iff.mpr
  simp only [light,decide_eq_true_eq,accept]
  constructor
  · intro e i f
    obtain ⟨w,q⟩ := e i ((eq i).mpr f)
    exact ⟨w,fun j a => (test i f j a).symm.trans (q j a)⟩
  · intro e i f
    obtain ⟨w,q⟩ := e i ((eq i).mp f)
    exact ⟨w,fun j a => (test i ((eq i).mp f) j a).trans (q j a)⟩

theorem from_clique (g : Guards Z) (b : D.Ample Z) (p : Clique G J) :
    ∃ S ∈ TestsAt 1, S ⊆ D.encode Z G := by
  let s := fun i => decide (i ∈ J)
  have u : Uniform (D.light Z s) := by
    intro n
    obtain ⟨k,a,l⟩ := p.1 n
    apply (D.supply b s k).weaken
    rintro r ⟨h,_,v⟩ i e
    exact D.repeat_light g (decide_eq_true a) h v (lt_of_lt_of_le (lt_of_lt_of_le e l)
      (D.strict.id_le k))
  refine ⟨_,⟨_,u,D.light_start _ _,D.light_fast _ _,rfl⟩,?_⟩
  rintro t ⟨a,l⟩
  have f : D.accept Z s t := of_decide_eq_true l
  refine ⟨a,fun k h => ?_⟩
  obtain ⟨m,z⟩ := f k h
  refine ⟨by simpa [m] using z k le_rfl,fun i e y => ?_⟩
  have no : i ∉ J := by
    intro w
    have := p.2 i w k (of_decide_eq_true m) e
    rw [y] at this
    contradiction
  simpa [s,no] using z i e.le

theorem shifted_often {P : ℕ → Prop} (h : Often P) (m : ℕ) :
    Often (fun t => ∃ r, t = r+m ∧ P r) := by
  obtain ⟨d,w⟩ := h
  refine ⟨d+m,fun a => ?_⟩
  obtain ⟨r,l,p,q⟩ := w a
  exact ⟨r+m,by omega,by omega,r,rfl,q⟩

def heights (S : ℕ → Prop) := {k | ∃ m, 0 < m ∧ S m ∧ D.level k m}

theorem heights_clique (g : Guards Z) {S : ℕ → Prop} (u : Returns S)
    (p : ∀ t, 0 < t → S t → t ∈ D.encode Z G) :
    Clique G (D.heights S) := by
  refine ⟨?_,?_⟩
  · intro i
    obtain ⟨m,a,v,b⟩ := u.multiples _ (D.positive i)
    obtain ⟨k,l,e⟩ := D.which a v
    exact ⟨k,⟨m,a,b,e⟩,l⟩
  · rintro i ⟨n,w,e,a⟩ j ⟨m,l,f,b⟩ h
    obtain ⟨s,o,_,d,_,_,q⟩ := (u.three _ (D.positive (j+1)) n n e e).late m
    have y := (D.level_shift (lt_trans h (Nat.lt_succ_self j)) d).mpr a
    by_contra! nr
    have z : G i j = false := by cases v : G i j <;> simp_all only [not_true_eq_false]
    apply g.bad i (s+n-m)
    apply (shifted_often (u.three _ (D.positive (j+1)) m (s+n) f q) m).weaken
    rintro _ ⟨r,rfl,_,k,_,t,x⟩
    have u' := (D.level_shift (Nat.lt_succ_self j) k).mpr b
    have v' := (D.level_shift (lt_trans h (Nat.lt_succ_self j)) k).mpr y
    rw [show r+m+(s+n-m) = r+(s+n) by omega]
    exact ⟨((p _ (by omega) t).2 _ u').2 i h z,((p _ (by omega) x).2 _ v').1⟩

theorem to_clique (g : Guards Z) {S : ℕ → Prop} (u : Returns S)
    (p : ∀ t, 0 < t → S t → t ∈ D.encode Z G) :
    HasClique G := ⟨_,D.heights_clique g u p⟩

theorem exact_code (g : Guards Z) (b : D.Ample Z) (G : Graph) :
    D.encode Z G ∈ central ↔ HasClique G := by
  constructor
  · rintro ⟨X,t,c,_m,T,f,h,x,U,o,v,w⟩
    exact D.to_clique g (satisfies h f o v) w
  · rintro ⟨J,p⟩
    obtain ⟨S,q,u⟩ := D.from_clique g b p
    obtain ⟨X,t,c,m,T,f,h,x,U,o,v,w⟩ := actual q
    exact ⟨X,t,c,m,T,f,h,x,U,o,v,fun i l a => u (w i l a)⟩

end Scale
end
end Blue

#print axioms Blue.Scale.easy
#print axioms Blue.Scale.local_code
#print axioms Blue.Scale.monotone_code
#print axioms Blue.Scale.light_start
#print axioms Blue.Scale.light_fast
#print axioms Blue.Scale.repeat_light
#print axioms Blue.Scale.from_clique
#print axioms Blue.Scale.shifted_often
#print axioms Blue.Scale.heights_clique
#print axioms Blue.Scale.to_clique
#print axioms Blue.Scale.exact_code
