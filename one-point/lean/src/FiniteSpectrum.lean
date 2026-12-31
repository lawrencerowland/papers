import CarryingSize
/-! One continuous choice of start can prescribe every increasing sequence of analytic answer sets to the finite size questions. Failure at all finite sizes forces a surjection onto Cantor space. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {E : Shade → Set P}
variable {F : ℕ → Set P} {q : P}

def labelled (A : Bank) (F : ℕ → Set P) (x : P) :=
  ∀ i, HasClique (A i) ↔ ∃ n, i = key n ∧ x ∈ F n

theorem blank : ¬HasClique (fun _ _ => false) := by
  rintro ⟨J,h,b⟩
  obtain ⟨a,u,_⟩ := h 0
  obtain ⟨j,p',r⟩ := h (a+1)
  exact Bool.noConfusion (b a u j p' r)

theorem tables {j : P → Baire} (v : Continuous j) (w : Injective j) (a : ∀ n, AnalyticSet (F n)) :
    ∃ g : P → Bank, Continuous g ∧ ∀ x, labelled (g x) F x := by
  choose h c b using fun i : ℕ => one_column v w (a i)
  let g : P → Bank := fun x i =>
    if i.unpair.1 = 1 then h i.unpair.2 x else fun _ _ => false
  refine ⟨g,continuous_pi fun i => ?_,fun x i => ?_⟩
  · by_cases e : i.unpair.1 = 1
    · simpa only [g,if_pos e] using c i.unpair.2
    · simp only [g,if_neg e];exact continuous_const
  constructor
  · intro y
    by_cases e : i.unpair.1 = 1
    · simp only [g,if_pos e] at y
      exact ⟨_,by rw [key,←e,Nat.pair_unpair],(b i.unpair.2 x).mp y⟩
    · simp only [g,if_neg e] at y
      exact (blank y).elim
  · rintro ⟨n,rfl,r⟩
    simpa [g,key] using (b n x).mpr r

theorem count_limit (w : labelled A F q) (u : Monotone F) (n : ℕ) :
    finiteTest step (start A) lamp n ↔ q ∈ F n := by
  constructor
  · rintro ⟨y,e,g⟩
    by_contra h
    apply too_many (y:=y)
    intro j
    apply must_see (A:=A) ⟨e,g⟩
    intro i b
    obtain ⟨m,rfl,d⟩ := (w i).mp b
    have t : n < m := lt_of_not_ge fun l => h (u l d)
    rw [indexed]
    exact ⟨⟨j.val,by have := j.isLt;omega⟩,rfl⟩
  exact fun e => realised_size ((w _).mpr ⟨_,rfl,e⟩)

theorem large_case (w : labelled A F q) (h : ∀ i, q ∉ F i) :
    ∀ K, works A K → Surjective (fun y : K => display y.val) := by
  intro K a
  apply every_hue a
  intro i e
  obtain ⟨m,_,p⟩ := (w i).mp e
  exact h m p

theorem prescribed_sizes {j : P → Baire} (v : Continuous j) (w : Injective j)
    (u : Monotone F) (a : ∀ n, AnalyticSet (F n)) :
    ∃ f : P → State, Continuous f ∧ ∀ x,
      f x ∈ insidePanel ∧ f x ∈ entire ∧ Chorus.found step (f x) lamp ∧
      (∀ n, finiteTest step (f x) lamp n ↔ x ∈ F n) ∧
      ((∀ n, x ∉ F n) → ∀ K ⊆ lamp, Chorus.carries step (f x) K →
        Surjective (fun y : K => display y.val)) := by
  obtain ⟨g,c,t⟩ := tables v w a
  exact ⟨_,start_cont.comp c,fun x => ⟨mem_range_self _,part (mem_range_self _),
    some_carrier (g x),count_limit (t x) u,fun d K b r => large_case (t x) d K ⟨b,r⟩⟩⟩

end
end Lens

#print axioms Lens.blank
#print axioms Lens.tables
#print axioms Lens.count_limit
#print axioms Lens.large_case
#print axioms Lens.prescribed_sizes
