import LensCouple
import LensRepeats
/-! The same full list supplies all translates, on the exact rank required by the comparison. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]

theorem copy_hue (x : Reel) (s : aligned x a (k+1) u f g) (v : Tag) (h : Hue) :
    ∃ j, 4 ≤ j ∧ j < last k ∧ ∀ i < p k, readAt k (x (a+p k*j+i)) = readAt k (turn 0 h (reel v i)) := by
  let l : Listing k := (front k v,take (k+1) (-f),take k (h-g))
  obtain ⟨j,q,b,r⟩ := offers l
  refine ⟨j,by omega,b,fun i m => ?_⟩
  have y : submask f k j = f := by funext n;simp [submask,show j ≠ 0 by omega]
  rw [within x s b.le m,r u,y,framed,early v m]
  change readAt k (turn ((pad (take (k+1) (-f))+f) (place k i))
    (pad (take k (h-g))+g) (block k (fill (front k v)) i)) = _
  rw [cancel f (Nat.lt_succ_of_le (place_le m)),read_turn,map_add,take_pad,← map_add,
    sub_add_cancel,←read_turn]
  exact preserve (alike (base (front k v)) i) rfl

def slot (n : ℕ) := 0 < n ∧ p (rank n + 1) ∣ n - p (rank n)

theorem exact_rank (d : p k ∣ t) (r : ¬p (k+1) ∣ t) : rank t = k := by
  have b : 0 < t := Nat.pos_of_ne_zero (fun q => r (by rw [q];exact dvd_zero _))
  exact le_antisymm (maximal r) (rank_ge b d)

theorem repeats_hue (u v : Tag) (hue : Hue) (k : ℕ) :
    Often (fun t => 0 < t ∧ p k ∣ t ∧ (¬p (k+1) ∣ t) ∧ ¬ slot t ∧
      ∀ i < p k, readAt k (reel u (t+i)) = readAt k (turn 0 hue (reel v i))) := by
  let P := p (k+1)
  have w : 0 < P := pos _
  refine ⟨P+P,fun n => ?_⟩
  let a := P*(n/P)+P
  have h : P*(n/P)+n%P=n := Nat.div_add_mod _ _
  have z := Nat.mod_lt n w
  have d : p (k+1) ∣ a := dvd_add (Nat.dvd_mul_right _ _) (dvd_refl _)
  obtain ⟨u',f,g,s⟩ := grid u d
  obtain ⟨j,l,b,q⟩ := copy_hue _ s v hue
  have t : p k*j + p k ≤ P := room b.le
  have m : n < a ∧ a ≤ n+P := by dsimp [a];omega
  have y : n < a+p k*j := m.1.trans_le (Nat.le_add_right _ _)
  have dv := dvd_add (dvd_trans (divides (Nat.le_succ k)) d) (Nat.dvd_mul_right (p k) j)
  have nd : ¬p (k+1) ∣ a+p k*j := by
    intro r
    have e := (Nat.dvd_add_right d).mp r
    have v := Nat.le_of_dvd (Nat.mul_pos (pos k) (by omega : 0 < j)) e
    change p k*j + p k ≤ p (k+1) at t
    have := pos k
    omega
  refine ⟨a+p k*j,y.le,by omega,lt_of_le_of_lt (Nat.zero_le _) y,dv,nd,?_,q⟩
  rintro ⟨_,r⟩
  have u := Nat.mul_le_mul_left (p k) l
  rw [exact_rank dv nd,Nat.add_sub_assoc (by omega : p k ≤ p k * j)] at r
  have e := (Nat.dvd_add_right d).mp r
  change p k*j + p k ≤ p (k+1) at t
  have := pos k
  have v := Nat.le_of_dvd (by omega : 0 < p k * j - p k) e
  omega

end
end Lens

#print axioms Lens.copy_hue
#print axioms Lens.exact_rank
#print axioms Lens.repeats_hue
