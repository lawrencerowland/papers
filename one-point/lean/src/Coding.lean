import Visits
import Mathlib.Topology.Baire.Lemmas

/-! Central tests as positive supports of uniformly recurrent words.
    The forward implication uses a ball missing the countably many
    possible orbit distances on its boundary. -/
namespace Blue
open Set Function TopologicalSpace Topology

theorem radius (d : ℕ → ℝ) {a : ℝ} (p : 0 < a) :
    ∃ r, 0 < r ∧ r < a ∧ ∀ n, d n ≠ r := by
  let F := fun n => ({d n}ᶜ : Set ℝ)
  have o : ∀ n, IsOpen (F n) := fun _ => isOpen_compl_singleton
  have w : ∀ n, Dense (F n) := fun n => dense_compl_singleton _
  obtain ⟨b,c,e⟩ := exists_between p
  obtain ⟨r,⟨l,h⟩,u⟩ := (dense_iInter_of_isOpen_nat o w).inter_open_nonempty (Ioo 0 a)
    isOpen_Ioo ⟨b,c,e⟩
  exact ⟨r,l,h,fun n hn => (mem_iInter.mp u n) hn.symm⟩

theorem binary {S : Set ℕ} :
    S ∈ central ↔ ∃ w, Uniform w ∧ w 0 = true ∧ ∀ i : ℕ, 0 < i → w i = true → i ∈ S := by
  classical
  constructor
  · rintro ⟨X,t,c,m,T,f,h,x,U,o,v,g⟩
    letI : MetricSpace X := metrizableSpaceMetric X
    obtain ⟨a,b,q⟩ := Metric.isOpen_iff.mp o x v
    let d := fun (n : ℕ) (y : X) => dist (T^[n] y) x
    have dc : ∀ i, Continuous (d i) := fun i => (f.iterate _).dist continuous_const
    obtain ⟨r,l,e,nr⟩ := radius (fun n => d n x) b
    let w := fun i => decide (d i x < r)
    refine ⟨w,?_,?_,fun i p g' => g i p (q (Metric.mem_ball.mpr ?_))⟩
    · let V := fun i => if d i x < r then {y | d i y < r} else {y | r < d i y}
      have vo : ∀ i, IsOpen (V i) := by
        intro i
        dsimp only [V]
        split
        · exact isOpen_lt (dc i) continuous_const
        · exact isOpen_lt continuous_const (dc i)
      have xv : ∀ i, x ∈ V i := by
        intro i
        dsimp only [V]
        split
        · assumption
        · rename_i l'
          exact lt_of_le_of_ne (le_of_not_gt l') (nr i).symm
      intro k
      have y : x ∈ ⋂ i ∈ Finset.range k, V i := mem_iInter₂.mpr (fun i _ => xv i)
      have s : IsOpen (⋂ i ∈ Finset.range k, V i) := isOpen_biInter_finset (fun i _ => vo i)
      apply (bounded h f x s ⟨_,y⟩).weaken
      rintro n ⟨_,p⟩ i u
      have z := mem_iInter₂.mp p i (Finset.mem_range.mpr u)
      have j : d (n+i) x = d i (T^[n] x) := by
        dsimp only [d]
        rw [Nat.add_comm,iterate_add_apply]
      dsimp only [w]
      rw [j]
      dsimp only [V] at z
      split at z
      · rename_i h'
        change d i (T^[n] x) < r at z
        simp [h',z]
      · rename_i h'
        change r < d i (T^[n] x) at z
        simp [h',not_lt_of_ge z.le]
    · simp [w,d,l]
    · exact lt_trans (of_decide_eq_true g') e
  · rintro ⟨w,h,v,e⟩
    obtain ⟨X,t,c,m,T,f,a,x,U,o,u,q⟩ := Orbit.positive h v
    exact ⟨X,t,c,m,T,f,a,x,U,o,u,fun i j b => e _ j (q i j b).2⟩

end Blue

#print axioms Blue.radius
#print axioms Blue.binary
