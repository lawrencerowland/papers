import SmallBlocks
open Set Function
namespace DayZero
variable {n m k l b t i j r s u v p q a d h z : ℕ}

open Mark

/- Each non-initial component has two copies of the selected
   word in each orientation. One whole component can be lost. -/
theorem two_places (e : Bool) (j : ℕ) :
    ∃ i : ℕ, 0 < i ∧ i < 5 ∧ i ≠ j ∧ decide (3 ≤ i) = e := by
  cases e
  · by_cases h : 1 = j
    · exact ⟨2,by decide,by decide,by omega,rfl⟩
    exact ⟨1,by decide,by decide,h,rfl⟩
  by_cases h : 3 = j
  · exact ⟨4,by decide,by decide,by omega,rfl⟩
  exact ⟨3,by decide,by decide,h,rfl⟩

theorem replicated {y : Row} (e : plainBlock (n+1) y) :
    ∃ (d : Bool) (j : ℕ), ∀ i : ℕ, 0 < i → i < 5 → i ≠ j →
      ∀ t < width n, y (i * width n + t) = side d (W (n+1) (i * width n + t)) := by
  obtain ⟨b,f|⟨a,_,f⟩⟩ := e
  · exact ⟨b,0,fun _ _ l _ _ p => f _ (in_cell l p)⟩
  by_cases u : a = 0
  · subst a
    refine ⟨!b,0,fun i h l _ t p => ?_⟩
    have := Nat.mul_pos h (pos n)
    rw [f _ (in_cell l p),modif,if_pos rfl,if_neg (by omega : i * width n + t ≠ 0),other]
  refine ⟨b,a / width n,fun i _ l k t p => ?_⟩
  rw [f _ (in_cell l p),modif,if_neg u,div_here p,if_neg (Ne.symm k)]

theorem present {y : Row} (e : plainBlock (n+1) y) :
    ∃ i < 5, ∀ t < width n, y (i * width n + t) = V n (slot n) t := by
  obtain ⟨b,j,p⟩ := replicated e
  obtain ⟨i,h,l,k,d⟩ := two_places b j
  refine ⟨i,l,fun t m => ?_⟩
  rw [p i h l k t m,at_slot h m,d]
  cases b <;> simp [side,twice]

def frequentPrefix (y : Row) (k : ℕ) :=
  ∃ w, ∀ t, ∃ s, t ≤ s ∧ s < t+w ∧ ∀ i < k, diary (s+i) = y i

theorem selected (n : ℕ) : frequentPrefix (V n (slot n)) (width n) := by
  refine ⟨2 * width (n+1),fun t => ?_⟩
  let b := width (n+1)
  let j := t / b + 1
  have low : t ≤ j*b := by
    have := Nat.div_add_mod t b
    have e := Nat.mod_lt t (show 0 < b from pos _)
    dsimp only [j]
    rw [Nat.succ_mul,Nat.mul_comm (t/b)]
    omega
  have high : j*b ≤ t+b := by
    have := Nat.div_add_mod t b
    dsimp only [j]
    rw [Nat.succ_mul,Nat.mul_comm (t/b)]
    omega
  obtain ⟨i,l,f⟩ := present (aligned (n+1) j)
  have v : i * width n < b := by
    dsimp only [b]
    simpa using in_cell l (pos n)
  refine ⟨j*b+i*width n,low.trans (Nat.le_add_right ..),?_,fun u a => ?_⟩
  · change j*b+i*width n < t + 2 * b
    omega
  rw [Nat.add_assoc]
  exact f u a

theorem frequent_smaller {x y : Row} (e : frequentPrefix x k) (b : l ≤ k)
    (a : ∀ t < l, y t = x t) : frequentPrefix y l := by
  obtain ⟨w,f⟩ := e
  refine ⟨w,fun t => ?_⟩
  obtain ⟨s,l,u,g⟩ := f t
  exact ⟨s,l,u,fun i h => (g i (lt_of_lt_of_le h b)).trans (a i h).symm⟩

def language := {x : Row | ∀ k, frequentPrefix x k}

theorem edits_live (h : 0 < a) : edit a ∈ language := by
  intro k
  obtain ⟨n,u,g⟩ := often a (a+k)
  have b := wid n
  have f := selected n
  rw [g] at f
  exact frequent_smaller f (by omega) fun _ e => edit_agrees h (by omega) (by omega)

theorem save_prefix (q : width k < width n) (d : t < width k) :
    V n (width k) t = W k t := by
  induction n with
  | zero => rw [width] at q;omega
  | succ n ih =>
    rcases lt_trichotomy (width k) (width n) with l|e|l
    · rw [growV (pos _) l (by omega),ih l]
    · rw [modif,if_neg (pos k).ne',Nat.div_eq_of_lt (show t < width n by omega),
        if_neg,plain_stable d (by
          by_contra z
          have f := growing (show n+1 ≤ k by omega)
          omega)]
      exact (Nat.div_pos (le_of_eq e.symm) (pos _)).ne'
    have f := growing (show n+1 ≤ k by
      by_contra z
      have := growing (show k ≤ n by omega)
      omega)
    omega

theorem actual_live : diary ∈ language := by
  intro k
  obtain ⟨n,u,g⟩ := often (width k) (width k)
  have b := wid n
  have c := wid k
  have f := selected n
  rw [g] at f
  refine frequent_smaller f (by omega) (fun t e => ?_)
  rw [diary_agrees (show t < width k by omega),save_prefix (by omega) (by omega)]

end DayZero

#print axioms DayZero.two_places
#print axioms DayZero.replicated
#print axioms DayZero.present
#print axioms DayZero.selected
#print axioms DayZero.frequent_smaller
#print axioms DayZero.edits_live
#print axioms DayZero.save_prefix
#print axioms DayZero.actual_live
