import Bundles

/-! Collections of diaries whose finite initial observations repeat together. -/
namespace Joint
open Set Classical
noncomputable section

abbrev Lamps := Set Dates

def Repeats (K : Lamps) :=
  ∀ F : Lamps, F ⊆ K → F.Finite → ∀ h : ℕ, ∃ d : ℕ,
    ∀ a : ℕ, ∃ r, a ≤ r ∧ r ≤ a+d ∧
      ∀ S ∈ F, ∀ i ≤ h, (r+i ∈ S ↔ i ∈ S)

/-- Only simultaneous *positive* observations need recur. -/
def Together (K : Lamps) :=
  ∀ F : Lamps, F ⊆ K → F.Finite → ∀ a h : ℕ, ∃ d : ℕ,
    ∀ b : ℕ, ∃ r, b ≤ r ∧ r ≤ b+d ∧
      ∀ S ∈ F, ∀ i ≤ h, a+i ∈ S → r+i ∈ S

theorem Repeats.together {K : Lamps} (p : Repeats K) : Together K := by
  intro F f g a h
  obtain ⟨d,v⟩ := p F f g (a+h)
  refine ⟨d+a,fun b => ?_⟩
  obtain ⟨r,l,u,z⟩ := v b
  refine ⟨r+a,by omega,by omega,fun S s i e t => ?_⟩
  rw [Nat.add_assoc]
  exact (z _ s (a+i) (by omega)).mpr t

def sees (F : Lamps) (n : ℕ) : Dates :=
  {t | ∀ S ∈ F, n ∈ S → t ∈ S}

def present (K : Lamps) (n : ℕ) (B : Dates) :=
  ∀ F : Lamps, F ⊆ K → F.Finite → PS (B ∩ sees F n)

variable {K F G : Lamps} {A B C S : Dates} {h n : ℕ}

theorem less (s : F ⊆ G) : sees G n ⊆ sees F n :=
  fun _ p t u => p t (s u)

theorem present.hits (e : present K n A) (p : S ∈ K) (t : n ∈ S) : PS (A ∩ S) :=
  (e {S} (singleton_subset_iff.mpr p) (finite_singleton S)).up
    (fun _ g => ⟨g.1,g.2 S (mem_singleton _) t⟩)

theorem present.total (e : present K n A) : PS A :=
  (e ∅ (empty_subset _) finite_empty).up (inter_subset_left _ _)

theorem present.up (e : present K n A) (s : A ⊆ B) : present K n B :=
  fun F p l => (e F p l).up (fun _ t => ⟨s t.1,t.2⟩)

theorem present.either (v : present K n (A ∪ B)) :
    present K n A ∨ present K n B := by
  by_contra! h
  obtain ⟨x,y⟩ := h
  unfold present at x y
  push_neg at x y
  obtain ⟨F,f,l,p⟩ := x
  obtain ⟨G,g,u,q⟩ := y
  have a := v _ (union_subset f g) (l.union u)
  have b : ((A ∪ B) ∩ sees (F ∪ G) n) ⊆ (A ∩ sees F n) ∪ (B ∩ sees G n) := by
    rintro t ⟨s,w⟩
    rcases s with s|s
    · exact Or.inl ⟨s,less (subset_union_left _ _) w⟩
    · exact Or.inr ⟨s,less (subset_union_right _ _) w⟩
  exact (a.up b).either.elim p q

theorem band (h : ℕ) : Set.Finite {i : ℕ | i ≤ h} := by
  have a : {i : ℕ | i ≤ h} = ↑(Finset.range (h+1)) := by
    ext n
    simp [Nat.lt_succ_iff]
  rw [a]
  exact Finset.finite_toSet _

theorem fullest (S : Dates) (h : ℕ) :
    ∃ a, ∀ r : ℕ, (∀ i ≤ h, a+i ∈ S → r+i ∈ S) → ∀ i ≤ h, r+i ∈ S → a+i ∈ S := by
  let J := fun t : ℕ => (Finset.range (h+1)).filter (fun i => t+i ∈ S)
  let p := fun t => (J t).card
  have b : (range p).Finite := by
    apply (band (h+1)).subset
    rintro _ ⟨t,rfl⟩
    exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  obtain ⟨_,⟨a,rfl⟩,v⟩ := b.exists_maximal_wrt id _ (range_nonempty _)
  refine ⟨a,fun r e i l u => ?_⟩
  have q : J a ⊆ J r := by
    intro j t
    obtain ⟨m,k⟩ := Finset.mem_filter.mp t
    exact Finset.mem_filter.mpr ⟨m,e j (Nat.le_of_lt_succ (Finset.mem_range.mp m)) k⟩
  have w : p a = p r := v _ (mem_range_self r) (Finset.card_le_card q)
  have z : i ∈ J a := by
    rw [Finset.eq_of_subset_of_card_le q (show p r ≤ p a from w.ge)]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le l),u⟩
  exact (Finset.mem_filter.mp z).2

theorem at_some_time (r : Together K) (s : S ∈ K) (p : Frequent (A ∩ S) h) :
    ∃ i ∈ S, present K i A := by
  obtain ⟨k,W⟩ := fullest S h
  by_contra! e
  have a (i : ℕ) : ∃ F : Lamps, F ⊆ K ∧ F.Finite ∧
      (i ≤ h → k+i ∈ S → ¬PS (A ∩ sees F (k+i))) := by
    by_cases l : i ≤ h ∧ k+i ∈ S
    · have b := e (k+i) l.2
      unfold present at b
      push_neg at b
      obtain ⟨F,f,v,t⟩ := b
      exact ⟨F,f,v,fun _ _ => t⟩
    · exact ⟨∅,empty_subset _,finite_empty,fun x y => (l ⟨x,y⟩).elim⟩
  choose f u g z using a
  let I := {i : ℕ | i ≤ h ∧ k+i ∈ S}
  have b : I.Finite := (band h).subset (fun _ t => t.1)
  let F := insert S (⋃ i ∈ I, f i)
  have v : F ⊆ K := insert_subset s (iUnion₂_subset (fun i _ => u i))
  have w : F.Finite := (b.biUnion (fun i _ => g i)).insert S
  obtain ⟨d,l⟩ := r F v w k h
  have q : PS (⋃ i ∈ I, A ∩ sees (f i) (k+i)) := by
    refine ⟨d+h,fun m L => ?_⟩
    obtain ⟨b',k₀,run⟩ := p m (L+d)
    refine ⟨b',k₀,fun j y m' => ?_⟩
    obtain ⟨t,c,k',e'⟩ := l j
    obtain ⟨n,⟨x,x'⟩,o,w'⟩ := run t (by omega) (by omega)
    let i := n-t
    have u' : i ≤ h := by change n-t ≤ h; omega
    have f' : t+i=n := Nat.add_sub_of_le o
    have i' : k+i ∈ S := W t (e' S (mem_insert _ _)) i u' (by rwa [f'])
    refine ⟨n,mem_iUnion₂.mpr ⟨i,⟨u',i'⟩,x,?_⟩,by omega,by omega⟩
    intro T z' t'
    have m'' : T ∈ F := mem_insert_of_mem _ (mem_iUnion₂.mpr ⟨i,⟨u',i'⟩,z'⟩)
    rw [← f']
    exact e' T m'' i u' t'
  obtain ⟨i,⟨y,x⟩,q'⟩ := q.finite_union b
  exact z i y x q'

end
end Joint

#print axioms Joint.Repeats.together
#print axioms Joint.less
#print axioms Joint.present.hits
#print axioms Joint.present.total
#print axioms Joint.present.up
#print axioms Joint.present.either
#print axioms Joint.band
#print axioms Joint.fullest
#print axioms Joint.at_some_time
