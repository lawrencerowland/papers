import Room

/-! Whole bundles are assigned to countably many people.
The calendar, bundle map and joint collection may all vary across requests. -/
namespace Joint
open Set Classical
noncomputable section

theorem all (Q : ℕ → Demand) (s : ∀ i, Sturdy (Q i)) :
    ∃ b : ℕ → ℕ, ∀ i, Room (Q i) univ → ∀ c, Q i {n | b n = c} := by
  let R := {A : Dates // Keep Q A}
  choose F H E M using fun r : R => give s r.property
  let a : R := ⟨univ,fun _ h => h⟩
  let f := Nat.rec (motive:=fun _ => R) a
    (fun i r => ⟨r.val \ F r i.unpair.1,M r i.unpair.1⟩)
  let W := fun i => F (f i) i.unpair.1
  have step (i : ℕ) : (f (i+1)).val = (f i).val \ W i := by
    change (f (Nat.succ i)).val = _
    simp only [f,W]
  have h : Antitone (fun i => (f i).val) := by
    apply antitone_nat_of_succ_le
    intro i
    rw [step]
    exact diff_subset _ _
  have y {i j n : ℕ} (e : i < j) (r : n ∈ W i) (p : n ∈ W j) : False := by
    have q : n ∈ (f (i+1)).val := h e (H _ _ p)
    rw [step] at q
    exact q.2 r
  let chooseIndex := fun n => if o : ∃ i, n ∈ W i then Classical.choose o else 0
  have z {i n : ℕ} (m : n ∈ W i) : chooseIndex n = i := by
    have o : ∃ i, n ∈ W i := ⟨_,m⟩
    simp only [chooseIndex,dif_pos o]
    rcases lt_trichotomy (Classical.choose o) i with t|t|t
    · exact (y t (Classical.choose_spec o) m).elim
    · exact t
    · exact (y t m (Classical.choose_spec o)).elim
  refine ⟨fun n => (chooseIndex n).unpair.2,fun i p c => ?_⟩
  let j := Nat.pair i c
  have g : Q i (W j) := by
    simp only [W,j,Nat.unpair_pair]
    exact E _ i p
  refine (s i).up g ?_
  intro n l
  simp only [mem_setOf,z l,j,Nat.unpair_pair]

def request (A : Dates) (u : ℕ → ℕ) (K : Lamps) (n : ℕ) : Demand :=
  fun J => present K n (A ∩ (u ⁻¹' J))

theorem robust (A : Dates) {u : ℕ → ℕ} (v : Escapes u) (K : Lamps) (n : ℕ) :
    Sturdy (request A u K n) := by
  refine ⟨?_,?_,?_⟩
  · exact fun p s => present.up p (inter_subset_inter (Subset.refl _) (preimage_mono s))
  · intro I J z
    unfold request at *
    rw [preimage_union,inter_union_distrib_left] at z
    exact present.either z
  · intro B p t
    exact (present.total p).notThin ((v.only_finite _ t).sub (inter_subset_right _ _))

theorem common_time {A S : Dates} {u : ℕ → ℕ} {K : Lamps} (r : Together K)
    (e : Escapes u) (s : S ∈ K) (v : PS (A ∩ S)) :
    ∃ n ∈ S, Room (request A u K n) univ := by
  obtain ⟨h,p⟩ := v
  obtain ⟨F,a,b⟩ := divide p e
  by_contra! z
  let U := fun n => {x | n ∈ S ∧ request A u K n (univ ∩ F x)}
  have c (n : ℕ) : (U n).Countable := by
    by_cases l : n ∈ S
    · have t : {x | request A u K n (univ ∩ F x)}.Countable :=
        by_contra fun f => z n l ⟨F,b,f⟩
      exact t.mono (fun _ q => q.2)
    · exact countable_empty.mono fun _ q => (l q.1).elim
  apply many_bits
  apply (countable_iUnion c).mono
  intro x _
  have e' : Frequent ((A ∩ (u ⁻¹' F x)) ∩ S) h := by
    rw [inter_right_comm]
    exact a x
  obtain ⟨n,o,g⟩ := at_some_time r s e'
  exact mem_iUnion.mpr ⟨n,o,by rw [univ_inter]; exact g⟩

theorem positive_bundles (A : ℕ → Dates) (u : ℕ → ℕ → ℕ) (K : ℕ → Lamps)
    (e : ∀ i, Escapes (u i)) (r : ∀ i, Together (K i)) :
    ∃ b : ℕ → ℕ, ∀ i, ∀ S ∈ K i, PS (A i ∩ S) →
      ∀ c, PS ({n ∈ A i | b (u i n) = c} ∩ S) := by
  let Q := fun j : ℕ => request (A j.unpair.1) (u j.unpair.1) (K j.unpair.1) j.unpair.2
  obtain ⟨b,w⟩ := all Q (fun j => robust _ (e _) _ _)
  refine ⟨b,fun i S s p c => ?_⟩
  obtain ⟨n,g,o⟩ := common_time (r i) (e i) s p
  have l := w (Nat.pair i n)
  simp only [Q,Nat.unpair_pair] at l
  exact (present.hits (l o c) s g)

theorem whole_bundles (A : ℕ → Dates) (u : ℕ → ℕ → ℕ) (K : ℕ → Lamps)
    (e : ∀ i, Escapes (u i)) (r : ∀ i, Repeats (K i)) :
    ∃ b : ℕ → ℕ, ∀ i, ∀ S ∈ K i, PS (A i ∩ S) →
      ∀ c, PS ({n ∈ A i | b (u i n) = c} ∩ S) :=
  positive_bundles A u K e fun i => (r i).together

end
end Joint

#print axioms Joint.all
#print axioms Joint.robust
#print axioms Joint.common_time
#print axioms Joint.positive_bundles
#print axioms Joint.whole_bundles
